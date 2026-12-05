module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Xu, "On the Proof of the Genčev-Rucki
   Conjecture for Multiple Apéry-Like Series", arXiv:2510.09052 (v1),
   https://arxiv.org/abs/2510.09052. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2510_09052.Defs

import PaperLib.NumberTheory.MultipleZeta.Basic
import PaperLib.NumberTheory.MultipleZeta.EulerSum
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.Instances.Int
import Papers.arxiv_2510_09052.ParametricAperySeries

/-!
# Parametric Differentiation and $t$-Harmonic Specializations (Theorem 4.2 & Corollary 4.3)

This module formalizes $k$-fold parametric differentiation in $a < 1$ ($a \notin \mathbb{Z}$) of
Equation `(4.6)` and its specialization at $a = 1/2$ to multiple $t$-harmonic sums from Section 4
of Ce Xu, *"On the Proof of the Genčev-Rucki Conjecture for Multiple Apéry-Like Series"*
(`arXiv:2510.09052v1`), proved under standard Lean axioms:

* **Theorem 4.2** (`theorem_4_2`): $k$-fold parametric differentiation in $a < 1$
  ($a \notin \mathbb{Z}$),
  $$\sum_{n=1}^\infty \frac{(a)_n}{n!\,n}\,\zeta_n^\star(\{2\}_r)\,\zeta_n(\{1\}_k; a) =
    2 \sum_{i + j = k,\, i, j \ge 0} \sum_{n=1}^\infty \frac{(-1)^{n-1}}{n^{2r + 1}}
      \frac{(a)_n}{(1 - a)_n}\,\zeta_n(\{1\}_i; a)\,\zeta_n^\star(\{1\}_j; 1 - a);$$
* **Corollary 4.3** (`corollary_4_3`): specialization at $a = 1/2$ to multiple $t$-harmonic and
  multiple $t$-harmonic star sums,
  $$\sum_{n=1}^\infty \frac{\binom{2n}{n}}{n 4^n}\,\zeta_n^\star(\{2\}_r)\,t_n(\{1\}_k) =
    2 \sum_{i + j = k,\, i, j \ge 0} \sum_{n=1}^\infty \frac{(-1)^{n-1}}{n^{2r + 1}}
      t_n(\{1\}_i)\,t_n^\star(\{1\}_j).$$

## Main declarations

* `Papers.arxiv_2510_09052.theorem_4_2`
* `Papers.arxiv_2510_09052.corollary_4_3`

## Source correspondence

Corresponds to `ConjectureGPAperySeries20251010.tex`
(`arXiv:2510.09052v1`), Section 4:
* Theorem 4.2 (`\label{Hypergenfunvtion0-main-resut-import}`,
  Eq. `\eqref{Hypergenfunvtion0-main-resut-import}`): `theorem_4_2`
* Corollary 4.3 (`\label{Hypergenfunvtion0-main-resut-import-cor}`,
  Eq. `\eqref{Hypergenfunvtion0-main-resut-import-cor}`): `corollary_4_3`

## Formalization Notes

* In Section 4, Theorem 4.2, the preprint states
  the identity for all $a \notin \mathbb{Z}$, omitting $a < 1$ needed for convergence of both
  sides; a compiling divergence counterexample at $a = 7/2$ is formalized in `Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2510_09052

open Complex Filter Finset Polynomial Set
open scoped BigOperators Nat Topology

/-! ### Theorem 4.2 and Corollary 4.3 via $k$-Fold Differentiation -/

section TheoremFourTwo

private lemma iteratedDeriv_lhs_term_eq (j n : ℕ) {x : ℝ} (hx_int : ∀ m : ℤ, x ≠ m) :
    iteratedDeriv j (fun y : ℝ ↦
      ((ascPochhammer ℝ (n + 1)).eval y / (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ)))) x =
      (j.factorial : ℝ) *
        ((ascPochhammer ℝ (n + 1)).eval x / (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ))) *
        hurwitzHarmonic (n + 1) (List.replicate j 1) x := by
  have hfun : (fun y : ℝ ↦
      ((ascPochhammer ℝ (n + 1)).eval y / (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ)))) =
      fun y : ℝ ↦ ((((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ))⁻¹) * (ascPochhammer ℝ (n + 1)).eval y := by
    ext y; ring
  rw [hfun, iteratedDeriv_const_mul_field,
    iteratedDeriv_ascPochhammer_eval_of_ne_int j (n + 1) x hx_int]
  ring

private lemma hasDerivAt_lhs_term (j r n : ℕ) {x : ℝ} (hx_int : ∀ m : ℤ, x ≠ m) :
    HasDerivAt
      (fun y : ℝ ↦
        ((ascPochhammer ℝ (n + 1)).eval y / (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ))) *
          MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2) *
          hurwitzHarmonic (n + 1) (List.replicate j 1) y)
      (((j + 1 : ℕ) : ℝ) *
        (((ascPochhammer ℝ (n + 1)).eval x / (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ))) *
          MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2) *
          hurwitzHarmonic (n + 1) (List.replicate (j + 1) 1) x))
      x := by
  have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦
      ((ascPochhammer ℝ (n + 1)).eval y / (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ)))) := by
    have hpoly : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ (ascPochhammer ℝ (n + 1)).eval y) := by
      induction n + 1 with
      | zero => simp only [ascPochhammer_zero, eval_one]; exact contDiff_const
      | succ m ih =>
        simp_rw [ascPochhammer_succ_eval]; exact ih.mul (contDiff_id.add contDiff_const)
    exact hpoly.div_const _
  have hd_iter : HasDerivAt
      (iteratedDeriv j (fun y : ℝ ↦
        ((ascPochhammer ℝ (n + 1)).eval y / (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ)))))
      (iteratedDeriv (j + 1) (fun y : ℝ ↦
        ((ascPochhammer ℝ (n + 1)).eval y / (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ)))) x) x := by
    rw [iteratedDeriv_succ]
    exact ((hcd.of_le (by simp)).differentiable_iteratedDeriv' j x).hasDerivAt
  have hcongr : (fun y : ℝ ↦
      ((ascPochhammer ℝ (n + 1)).eval y / (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ))) *
        MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2) *
        hurwitzHarmonic (n + 1) (List.replicate j 1) y) =ᶠ[𝓝 x]
      fun y : ℝ ↦
        (MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2) * (j.factorial : ℝ)⁻¹) *
          iteratedDeriv j (fun z : ℝ ↦
            ((ascPochhammer ℝ (n + 1)).eval z / (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ)))) y := by
    have hopen : IsOpen {y : ℝ | ∀ m : ℤ, y ≠ m} := by
      have heq : {y : ℝ | ∀ m : ℤ, y ≠ m} = (Set.range (Int.cast : ℤ → ℝ))ᶜ := by
        ext y; simp [eq_comm]
      rw [heq]
      exact Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl
    filter_upwards [hopen.mem_nhds hx_int] with y hy
    rw [iteratedDeriv_lhs_term_eq j n hy]
    field_simp [hj_ne]
  refine (hd_iter.const_mul
    (MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2) *
      (j.factorial : ℝ)⁻¹)).congr_of_eventuallyEq
    hcongr |>.congr_deriv ?_
  rw [iteratedDeriv_lhs_term_eq (j + 1) n hx_int, Nat.factorial_succ]
  push_cast
  field_simp [hj_ne]

private lemma exists_abs_ascPochhammer_div_factorial_le_on_Icc {u v : ℝ} (huv : u ≤ v)
    (hv1 : v < 1) (hIcc : ∀ x ∈ Set.Icc u v, ∀ m : ℤ, x ≠ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Set.Icc u v, ∀ n : ℕ,
      |(ascPochhammer ℝ n).eval y| / (n ! : ℝ) ≤ C * ((n : ℝ) + 1) ^ (v - 1) := by
  obtain ⟨Cp, hCp, hP_le⟩ := exists_abs_ascPochhammer_div_factorial_le hv1
  let R : ℝ := max |u| |v|
  have hR_nn : 0 ≤ R := le_trans (abs_nonneg u) (le_max_left _ _)
  have hR_eval_nn : ∀ k : ℕ, 0 ≤ (ascPochhammer ℝ k).eval R := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih => rw [ascPochhammer_succ_eval]; positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (R + 1)
  have hM_val_pos : 0 < |(ascPochhammer ℝ M).eval v| := by
    rw [abs_pos, ne_eq, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨l, _, hl⟩
    exact hIcc v ⟨huv, le_rfl⟩ (-(l : ℤ)) (by push_cast; linarith)
  have hbound_R : ∀ k : ℕ, ∀ y ∈ Set.Icc u v,
      |(ascPochhammer ℝ k).eval y| ≤ (ascPochhammer ℝ k).eval R := by
    intro k y hy
    have hyR : |y| ≤ R := abs_le.mpr
      ⟨by linarith [hy.1, neg_abs_le u, le_max_left |u| |v|],
       by linarith [hy.2, le_abs_self v, le_max_right |u| |v|]⟩
    induction k with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
      have h1 : |y + (m : ℝ)| ≤ R + (m : ℝ) :=
        (abs_add_le y (m : ℝ)).trans
          (by rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]; linarith)
      exact mul_le_mul ih h1 (abs_nonneg _) (hR_eval_nn m)
  have htail_le : ∀ d : ℕ, ∀ y ∈ Set.Icc u v,
      |(ascPochhammer ℝ (M + d)).eval y| ≤
        ((ascPochhammer ℝ M).eval R / |(ascPochhammer ℝ M).eval v|) *
          |(ascPochhammer ℝ (M + d)).eval v| := by
    intro d y hy
    induction d with
    | zero =>
      simp only [Nat.add_zero]
      exact (hbound_R M y hy).trans_eq (div_mul_cancel₀ _ hM_val_pos.ne').symm
    | succ d ih =>
      rw [← Nat.add_assoc, ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul, abs_mul]
      have hpos_y : 0 < y + ((M + d : ℕ) : ℝ) := by
        have : R + 1 < ((M + d : ℕ) : ℝ) :=
          hM.trans_le (by exact_mod_cast Nat.le_add_right M d)
        linarith [hy.1, neg_abs_le u, le_max_left |u| |v|]
      have hpos_v : 0 < v + ((M + d : ℕ) : ℝ) := by linarith [hy.2]
      rw [abs_of_pos hpos_y, abs_of_pos hpos_v]
      have hnn_ratio : 0 ≤ (ascPochhammer ℝ M).eval R / |(ascPochhammer ℝ M).eval v| :=
        div_nonneg (hR_eval_nn M) (abs_nonneg _)
      have hy_le_v : y + ((M + d : ℕ) : ℝ) ≤ v + ((M + d : ℕ) : ℝ) := by linarith [hy.2]
      exact (mul_le_mul ih hy_le_v hpos_y.le
        (mul_nonneg hnn_ratio (abs_nonneg _))).trans_eq (by ring)
  let C_ratio : ℝ := (ascPochhammer ℝ M).eval R / |(ascPochhammer ℝ M).eval v|
  have hC_ratio_nn : 0 ≤ C_ratio := div_nonneg (hR_eval_nn M) (abs_nonneg _)
  let C_init : ℝ := Finset.sup' (range (M + 1)) nonempty_range_add_one
    fun n ↦ ((ascPochhammer ℝ n).eval R / (n ! : ℝ)) / ((n : ℝ) + 1) ^ (v - 1)
  refine ⟨max (C_ratio * Cp) C_init,
    le_trans (mul_nonneg hC_ratio_nn hCp) (le_max_left _ _), fun y hy n ↦ ?_⟩
  rcases le_or_gt n M with hn | hn
  · have hle : ((ascPochhammer ℝ n).eval R / (n ! : ℝ)) / ((n : ℝ) + 1) ^ (v - 1) ≤
        max (C_ratio * Cp) C_init :=
      (Finset.le_sup' (fun m ↦ ((ascPochhammer ℝ m).eval R / (m ! : ℝ)) /
        ((m : ℝ) + 1) ^ (v - 1)) (mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_right _ _)
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)] at hle
    exact (div_le_div_of_nonneg_right (hbound_R n y hy) (by positivity)).trans hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn.le
    calc
      |(ascPochhammer ℝ (M + d)).eval y| / ((M + d)! : ℝ)
        ≤ (C_ratio * |(ascPochhammer ℝ (M + d)).eval v|) / ((M + d)! : ℝ) :=
            div_le_div_of_nonneg_right (htail_le d y hy) (by positivity)
      _ = C_ratio * (|(ascPochhammer ℝ (M + d)).eval v| / ((M + d)! : ℝ)) := by ring
      _ ≤ C_ratio * (Cp * (((M + d : ℕ) : ℝ) + 1) ^ (v - 1)) :=
            mul_le_mul_of_nonneg_left (hP_le (M + d)) hC_ratio_nn
      _ ≤ max (C_ratio * Cp) C_init * (((M + d : ℕ) : ℝ) + 1) ^ (v - 1) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)

private lemma iteratedDeriv_lhs_series_eq {u v : ℝ} (hv1 : v < 1)
    (hIcc : ∀ x ∈ Set.Icc u v, ∀ m : ℤ, x ≠ m) (r j : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo u v) :
    iteratedDeriv j (fun y : ℝ ↦
      ∑' n : ℕ,
        ((ascPochhammer ℝ (n + 1)).eval y / (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ))) *
          MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2)) x =
      (j.factorial : ℝ) * ∑' n : ℕ,
        ((ascPochhammer ℝ (n + 1)).eval x / (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ))) *
          MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2) *
          hurwitzHarmonic (n + 1) (List.replicate j 1) x := by
  have huv : u ≤ v := (hx.1.trans hx.2).le
  have hstar_bound : ∃ M_s : ℝ, 0 ≤ M_s ∧ ∀ n : ℕ,
      MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2) ≤ M_s := by
    cases r with
    | zero => exact ⟨1, zero_le_one, fun n ↦ by simp⟩
    | succ m =>
      refine ⟨MultipleZeta.multipleZetaStar (List.replicate (m + 1) 2),
        (MultipleZeta.unsignedHarmonicStar_nonneg 1 _).trans
          (MultipleZeta.unsignedHarmonicStar_le_multipleZetaStar
            (fun c hc ↦ by rw [List.eq_of_mem_replicate hc]; omega)
            (fun _ ↦ by simp) 1),
        fun n ↦ MultipleZeta.unsignedHarmonicStar_le_multipleZetaStar
          (fun c hc ↦ by rw [List.eq_of_mem_replicate hc]; omega)
          (fun _ ↦ by simp) (n + 1)⟩
  obtain ⟨M_s, hMs, hstar_le⟩ := hstar_bound
  obtain ⟨Cp, hCp, hP_le⟩ := exists_abs_ascPochhammer_div_factorial_le_on_Icc huv hv1 hIcc
  have hε : 0 < (1 - v) / 2 := by linarith
  induction j generalizing x with
  | zero => simp
  | succ m ih =>
    obtain ⟨Ch, hCh, hH_le⟩ := exists_abs_hurwitzHarmonic_replicate_one_le u v huv hIcc (m + 1)
    obtain ⟨Clog, hClog, hlog_le⟩ := exists_log_pow_le_rpow (m + 1) hε
    let B : ℝ := ((m + 1 : ℕ) : ℝ) * Cp * M_s * Ch * Clog * (3 : ℝ) ^ ((1 - v) / 2)
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    have hu_sum : Summable (fun n : ℕ ↦ B * ((n + 1 : ℕ) : ℝ) ^ ((v - 3) / 2)) :=
      ((summable_nat_add_iff 1).mpr
        (Real.summable_nat_rpow.mpr (by linarith : (v - 3) / 2 < -1))).mul_left B
    have hderiv_tsum : HasDerivAt
        (fun y : ℝ ↦ ∑' n : ℕ,
          ((ascPochhammer ℝ (n + 1)).eval y / (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ))) *
            MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2) *
            hurwitzHarmonic (n + 1) (List.replicate m 1) y)
        (∑' n : ℕ, ((m + 1 : ℕ) : ℝ) *
          (((ascPochhammer ℝ (n + 1)).eval x / (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ))) *
            MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2) *
            hurwitzHarmonic (n + 1) (List.replicate (m + 1) 1) x)) x := by
      refine hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo (convex_Ioo u v).isPreconnected
        (fun n y hy ↦ hasDerivAt_lhs_term m r n (hIcc y (Set.Ioo_subset_Icc_self hy)))
        (fun n y hy ↦ ?_) hx ?_ hx
      · have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hpow_le : (((n + 1 : ℕ) : ℝ) + 1) ^ (v - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (v - 1) :=
          Real.rpow_le_rpow_of_nonpos hn1_pos (by linarith) (by linarith)
        have hlog_n : (Real.log (((n + 1 : ℕ) : ℝ) + 2)) ^ (m + 1) ≤
            Clog * (3 * ((n + 1 : ℕ) : ℝ)) ^ ((1 - v) / 2) :=
          (hlog_le (((n + 1 : ℕ) : ℝ) + 2) (by linarith)).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity)
              (by linarith [show (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos n])
              hε.le) hClog)
        have hstar_nn : 0 ≤ MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2) :=
          MultipleZeta.unsignedHarmonicStar_nonneg _ _
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)),
          abs_div, abs_of_pos (by positivity : (0 : ℝ) < (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ))),
          abs_of_nonneg hstar_nn, ← div_div]
        calc
          ((m + 1 : ℕ) : ℝ) *
              ((|(ascPochhammer ℝ (n + 1)).eval y| / ((n + 1)! : ℝ)) / ((n + 1 : ℕ) : ℝ) *
                MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2) *
                |hurwitzHarmonic (n + 1) (List.replicate (m + 1) 1) y|)
            ≤ ((m + 1 : ℕ) : ℝ) *
                (((Cp * ((n + 1 : ℕ) : ℝ) ^ (v - 1)) / ((n + 1 : ℕ) : ℝ)) * M_s *
                  (Ch * (Real.log (((n + 1 : ℕ) : ℝ) + 2)) ^ (m + 1))) := by
              have h1 := (hP_le y (Set.Ioo_subset_Icc_self hy) (n + 1)).trans
                (mul_le_mul_of_nonneg_left hpow_le hCp)
              have h2 := hstar_le n
              have h3 := hH_le y (Set.Ioo_subset_Icc_self hy) (n + 1)
              gcongr
          _ ≤ ((m + 1 : ℕ) : ℝ) *
                (((Cp * ((n + 1 : ℕ) : ℝ) ^ (v - 1)) / ((n + 1 : ℕ) : ℝ)) * M_s *
                  (Ch * (Clog * (3 * ((n + 1 : ℕ) : ℝ)) ^ ((1 - v) / 2)))) := by gcongr
          _ = B * ((n + 1 : ℕ) : ℝ) ^ ((v - 3) / 2) := by
              dsimp only [B]
              rw [Real.mul_rpow zero_le_three hn1_pos.le, div_eq_mul_inv, ← Real.rpow_neg_one]
              have hgrp : ((m + 1 : ℕ) : ℝ) *
                  (Cp * ((n + 1 : ℕ) : ℝ) ^ (v - 1) * ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) * M_s *
                    (Ch * (Clog * ((3 : ℝ) ^ ((1 - v) / 2) *
                      ((n + 1 : ℕ) : ℝ) ^ ((1 - v) / 2))))) =
                  (((m + 1 : ℕ) : ℝ) * Cp * M_s * Ch * Clog * (3 : ℝ) ^ ((1 - v) / 2)) *
                    (((n + 1 : ℕ) : ℝ) ^ (v - 1) * ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
                      ((n + 1 : ℕ) : ℝ) ^ ((1 - v) / 2)) := by ring
              rw [hgrp, ← Real.rpow_add hn1_pos, ← Real.rpow_add hn1_pos]
              have hexp : v - 1 + -1 + (1 - v) / 2 = (v - 3) / 2 := by ring
              rw [hexp]
      · obtain ⟨Ch', hCh', hH'_le⟩ := exists_abs_hurwitzHarmonic_replicate_one_le u v huv hIcc m
        obtain ⟨Clog', hClog', hlog'_le⟩ := exists_log_pow_le_rpow m hε
        let B' : ℝ := Cp * M_s * Ch' * Clog' * (3 : ℝ) ^ ((1 - v) / 2)
        have hB' : 0 ≤ B' := by dsimp only [B']; positivity
        have hu' : Summable (fun n : ℕ ↦ B' * ((n + 1 : ℕ) : ℝ) ^ ((v - 3) / 2)) :=
          ((summable_nat_add_iff 1).mpr
            (Real.summable_nat_rpow.mpr (by linarith : (v - 3) / 2 < -1))).mul_left B'
        refine Summable.of_norm (hu'.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hpow_le : (((n + 1 : ℕ) : ℝ) + 1) ^ (v - 1) ≤ ((n + 1 : ℕ) : ℝ) ^ (v - 1) :=
          Real.rpow_le_rpow_of_nonpos hn1_pos (by linarith) (by linarith)
        have hlog_n : (Real.log (((n + 1 : ℕ) : ℝ) + 2)) ^ m ≤
            Clog' * (3 * ((n + 1 : ℕ) : ℝ)) ^ ((1 - v) / 2) :=
          (hlog'_le (((n + 1 : ℕ) : ℝ) + 2) (by linarith)).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity)
              (by linarith [show (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos n])
              hε.le) hClog')
        have hstar_nn : 0 ≤ MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2) :=
          MultipleZeta.unsignedHarmonicStar_nonneg _ _
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ))),
          abs_of_nonneg hstar_nn, ← div_div]
        calc
          (|(ascPochhammer ℝ (n + 1)).eval x| / ((n + 1)! : ℝ)) / ((n + 1 : ℕ) : ℝ) *
              MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2) *
              |hurwitzHarmonic (n + 1) (List.replicate m 1) x|
            ≤ ((Cp * ((n + 1 : ℕ) : ℝ) ^ (v - 1)) / ((n + 1 : ℕ) : ℝ)) * M_s *
                (Ch' * (Real.log (((n + 1 : ℕ) : ℝ) + 2)) ^ m) := by
              have h1 := (hP_le x (Set.Ioo_subset_Icc_self hx) (n + 1)).trans
                (mul_le_mul_of_nonneg_left hpow_le hCp)
              have h2 := hstar_le n
              have h3 := hH'_le x (Set.Ioo_subset_Icc_self hx) (n + 1)
              gcongr
          _ ≤ ((Cp * ((n + 1 : ℕ) : ℝ) ^ (v - 1)) / ((n + 1 : ℕ) : ℝ)) * M_s *
                (Ch' * (Clog' * (3 * ((n + 1 : ℕ) : ℝ)) ^ ((1 - v) / 2))) := by gcongr
          _ = B' * ((n + 1 : ℕ) : ℝ) ^ ((v - 3) / 2) := by
              dsimp only [B']
              rw [Real.mul_rpow zero_le_three hn1_pos.le, div_eq_mul_inv, ← Real.rpow_neg_one]
              have hgrp : Cp * ((n + 1 : ℕ) : ℝ) ^ (v - 1) * ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) * M_s *
                  (Ch' * (Clog' * ((3 : ℝ) ^ ((1 - v) / 2) *
                    ((n + 1 : ℕ) : ℝ) ^ ((1 - v) / 2)))) =
                  (Cp * M_s * Ch' * Clog' * (3 : ℝ) ^ ((1 - v) / 2)) *
                    (((n + 1 : ℕ) : ℝ) ^ (v - 1) * ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
                      ((n + 1 : ℕ) : ℝ) ^ ((1 - v) / 2)) := by ring
              rw [hgrp, ← Real.rpow_add hn1_pos, ← Real.rpow_add hn1_pos]
              have hexp : v - 1 + -1 + (1 - v) / 2 = (v - 3) / 2 := by ring
              rw [hexp]
    have hev_ih : iteratedDeriv m (fun y : ℝ ↦
        ∑' n : ℕ,
          ((ascPochhammer ℝ (n + 1)).eval y / (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ))) *
            MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2)) =ᶠ[𝓝 x]
        fun y : ℝ ↦ (m.factorial : ℝ) * ∑' n : ℕ,
          ((ascPochhammer ℝ (n + 1)).eval y / (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ))) *
            MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2) *
            hurwitzHarmonic (n + 1) (List.replicate m 1) y := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using ih hy
    rw [iteratedDeriv_succ, hev_ih.deriv_eq, (hderiv_tsum.const_mul (m.factorial : ℝ)).deriv]
    simp_rw [← mul_assoc]
    rw [← tsum_mul_left, Nat.factorial_succ, Nat.cast_mul]
    ring
    rw [← tsum_mul_left]
    simp_rw [mul_assoc]

private lemma iteratedDeriv_rhs_partialSum_eq (j r N : ℕ) {x : ℝ} (hx_int : ∀ m : ℤ, x ≠ m) :
    iteratedDeriv j (fun y : ℝ ↦
      2 * ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℝ) ^ (n - 1) *
          ((ascPochhammer ℝ n).eval y / (ascPochhammer ℝ n).eval (1 - y)) *
          (1 / (n : ℝ) ^ (2 * r + 1))) x =
      (j.factorial : ℝ) * (2 * ∑ p ∈ Finset.antidiagonal j, ∑ n ∈ Finset.Icc 1 N,
        ((-1 : ℝ) ^ (n - 1) / (n : ℝ) ^ (2 * r + 1)) *
          ((ascPochhammer ℝ n).eval x / (ascPochhammer ℝ n).eval (1 - x)) *
          hurwitzHarmonic n (List.replicate p.1 1) x *
          hurwitzHarmonicStar n (List.replicate p.2 1) (1 - x)) := by
  have hfun : (fun y : ℝ ↦
      2 * ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℝ) ^ (n - 1) *
          ((ascPochhammer ℝ n).eval y / (ascPochhammer ℝ n).eval (1 - y)) *
          (1 / (n : ℝ) ^ (2 * r + 1))) =
      fun y : ℝ ↦ ∑ n ∈ Finset.Icc 1 N,
        (2 * ((-1 : ℝ) ^ (n - 1) / (n : ℝ) ^ (2 * r + 1))) *
          ((ascPochhammer ℝ n).eval y * ((ascPochhammer ℝ n).eval (1 - y))⁻¹) := by
    ext y; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_; ring
  have hterm_cd : ∀ n : ℕ, ContDiffAt ℝ j
      (fun y : ℝ ↦ (ascPochhammer ℝ n).eval y) x ∧
      ContDiffAt ℝ j (fun y : ℝ ↦ ((ascPochhammer ℝ n).eval (1 - y))⁻¹) x := by
    intro n
    have hpoly : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ (ascPochhammer ℝ n).eval y) := by
      induction n with
      | zero => simp only [ascPochhammer_zero, eval_one]; exact contDiff_const
      | succ m ih =>
        simp_rw [ascPochhammer_succ_eval]; exact ih.mul (contDiff_id.add contDiff_const)
    have h1x_ne : (ascPochhammer ℝ n).eval (1 - x) ≠ 0 := by
      rw [ne_eq, ascPochhammer_eval_eq_zero_iff]; rintro ⟨l, _, hl⟩
      exact hx_int ((l : ℤ) + 1) (by push_cast; linarith)
    exact ⟨(hpoly.of_le (by exact_mod_cast le_top)).contDiffAt,
      ((hpoly.comp (contDiff_const.sub contDiff_id)).contDiffAt.inv h1x_ne).of_le
        (by exact_mod_cast le_top)⟩
  have hsum_cd : ∀ n ∈ Finset.Icc 1 N, ContDiffAt ℝ j
      (fun y : ℝ ↦
        (2 * ((-1 : ℝ) ^ (n - 1) / (n : ℝ) ^ (2 * r + 1))) *
          ((ascPochhammer ℝ n).eval y * ((ascPochhammer ℝ n).eval (1 - y))⁻¹)) x := fun n _ ↦
    contDiffAt_const.mul ((hterm_cd n).1.mul (hterm_cd n).2)
  rw [hfun, ← Finset.sum_fn, iteratedDeriv_sum hsum_cd]
  have hleib : ∀ n : ℕ,
      iteratedDeriv j (fun y : ℝ ↦
        (2 * ((-1 : ℝ) ^ (n - 1) / (n : ℝ) ^ (2 * r + 1))) *
          ((ascPochhammer ℝ n).eval y * ((ascPochhammer ℝ n).eval (1 - y))⁻¹)) x =
      (j.factorial : ℝ) * (2 * ((-1 : ℝ) ^ (n - 1) / (n : ℝ) ^ (2 * r + 1))) *
        ∑ p ∈ Finset.antidiagonal j,
          ((ascPochhammer ℝ n).eval x / (ascPochhammer ℝ n).eval (1 - x)) *
            hurwitzHarmonic n (List.replicate p.1 1) x *
            hurwitzHarmonicStar n (List.replicate p.2 1) (1 - x) := by
    intro n
    have hantidiag :
        (∑ p₁ ∈ range (j + 1),
          (j.choose p₁ : ℝ) * iteratedDeriv p₁ (fun y : ℝ ↦ (ascPochhammer ℝ n).eval y) x *
            iteratedDeriv (j - p₁) (fun y : ℝ ↦ ((ascPochhammer ℝ n).eval (1 - y))⁻¹) x) =
        ∑ p ∈ Finset.antidiagonal j,
          (j.choose p.1 : ℝ) * iteratedDeriv p.1 (fun y : ℝ ↦ (ascPochhammer ℝ n).eval y) x *
            iteratedDeriv p.2 (fun y : ℝ ↦ ((ascPochhammer ℝ n).eval (1 - y))⁻¹) x := by
      symm
      refine Finset.sum_bij (fun p _ ↦ p.1)
        (fun p hp ↦ mem_range.mpr (by have := Finset.mem_antidiagonal.mp hp; omega))
        (fun p₁ hp₁ p₂ hp₂ h ↦ by
          have := Finset.mem_antidiagonal.mp hp₁
          have := Finset.mem_antidiagonal.mp hp₂
          exact Prod.ext h (by omega))
        (fun k hk ↦ ⟨⟨k, j - k⟩, Finset.mem_antidiagonal.mpr (by have := mem_range.mp hk; omega),
          rfl⟩)
        (fun p hp ↦ by
          have hp_eq := Finset.mem_antidiagonal.mp hp
          rw [show j - p.1 = p.2 by omega])
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul (hterm_cd n).1 (hterm_cd n).2,
      hantidiag]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_eq : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
    have hchoose_mul : (j.choose p.1 : ℝ) * (p.1.factorial : ℝ) * (p.2.factorial : ℝ) =
        (j.factorial : ℝ) := by
      have hc := Nat.choose_mul_factorial_mul_factorial (by omega : p.1 ≤ j)
      rw [show j - p.1 = p.2 by omega] at hc
      exact_mod_cast hc
    rw [iteratedDeriv_ascPochhammer_eval_of_ne_int p.1 n x hx_int,
      iteratedDeriv_inv_ascPochhammer_eval_one_sub_of_ne_int p.2 n x hx_int]
    calc
      (2 * ((-1 : ℝ) ^ (n - 1) / (n : ℝ) ^ (2 * r + 1))) *
          ((j.choose p.1 : ℝ) *
            ((p.1.factorial : ℝ) * (ascPochhammer ℝ n).eval x *
              hurwitzHarmonic n (List.replicate p.1 1) x) *
            ((p.2.factorial : ℝ) * ((ascPochhammer ℝ n).eval (1 - x))⁻¹ *
              hurwitzHarmonicStar n (List.replicate p.2 1) (1 - x)))
        = ((j.choose p.1 : ℝ) * (p.1.factorial : ℝ) * (p.2.factorial : ℝ)) *
            (2 * ((-1 : ℝ) ^ (n - 1) / (n : ℝ) ^ (2 * r + 1))) *
            (((ascPochhammer ℝ n).eval x / (ascPochhammer ℝ n).eval (1 - x)) *
              hurwitzHarmonic n (List.replicate p.1 1) x *
              hurwitzHarmonicStar n (List.replicate p.2 1) (1 - x)) := by
          rw [div_eq_mul_inv]; ring
      _ = (j.factorial : ℝ) * (2 * ((-1 : ℝ) ^ (n - 1) / (n : ℝ) ^ (2 * r + 1))) *
            (((ascPochhammer ℝ n).eval x / (ascPochhammer ℝ n).eval (1 - x)) *
              hurwitzHarmonic n (List.replicate p.1 1) x *
              hurwitzHarmonicStar n (List.replicate p.2 1) (1 - x)) := by
          rw [hchoose_mul]
  simp_rw [hleib, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

/-- **Theorem 4.2 (`\label{Hypergenfunvtion0-main-resut-import}`,
Eq. `\eqref{Hypergenfunvtion0-main-resut-import}`)**:
for every $k, r \in \mathbb{N}$ and every real $a < 1$ with $a \notin \mathbb{Z}$,
$$\sum_{n=1}^\infty \frac{(a)_n}{n!\,n}\,\zeta_n^\star(\{2\}_r)\,\zeta_n(\{1\}_k; a) =
  2 \sum_{i + j = k,\, i, j \ge 0} \sum_{n=1}^\infty \frac{(-1)^{n-1}}{n^{2r + 1}}
    \frac{(a)_n}{(1 - a)_n}\,\zeta_n(\{1\}_i; a)\,\zeta_n^\star(\{1\}_j; 1 - a),$$
where each inner alternating series is interpreted as the limit of its partial sums. -/
theorem theorem_4_2 (k r : ℕ) {a : ℝ} (ha1 : a < 1) (ha_int : ∀ m : ℤ, a ≠ m) :
    Filter.Tendsto
      (fun N : ℕ ↦ 2 * ∑ p ∈ Finset.antidiagonal k, ∑ n ∈ Finset.Icc 1 N,
        ((-1 : ℝ) ^ (n - 1) / (n : ℝ) ^ (2 * r + 1)) *
          ((ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval (1 - a)) *
          hurwitzHarmonic n (List.replicate p.1 1) a *
          hurwitzHarmonicStar n (List.replicate p.2 1) (1 - a))
      Filter.atTop
      (𝓝 (∑' n : ℕ,
        ((ascPochhammer ℝ (n + 1)).eval a /
          (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ))) *
          MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2) *
          hurwitzHarmonic (n + 1) (List.replicate k 1) a)) := by
  set M : ℤ := ⌊a⌋
  have hMa : (M : ℝ) < a := lt_of_le_of_ne (Int.floor_le a) (ha_int M).symm
  have ha_top : a < min ((M : ℝ) + 1) 1 := lt_min (Int.lt_floor_add_one a) ha1
  let u : ℝ := ((M : ℝ) + a) / 2
  let v : ℝ := (a + min ((M : ℝ) + 1) 1) / 2
  have hua : u < a := by dsimp only [u]; linarith
  have hav : a < v := by dsimp only [v]; linarith
  have hv1 : v < 1 := by dsimp only [v]; linarith [min_le_right ((M : ℝ) + 1) (1 : ℝ)]
  have hvM1 : v < (M : ℝ) + 1 := by dsimp only [v]; linarith [min_le_left ((M : ℝ) + 1) (1 : ℝ)]
  have huv : u ≤ v := (hua.trans hav).le
  have hIcc : ∀ x ∈ Set.Icc u v, ∀ m : ℤ, x ≠ m := fun x hx m h ↦ by
    have hM_lt : (M : ℝ) < x := by dsimp only [u] at hx; linarith [hx.1]
    have hx_lt : x < (M : ℝ) + 1 := by linarith [hx.2]
    have h1 : M < m := by exact_mod_cast (h ▸ hM_lt)
    have h2 : m < M + 1 := by exact_mod_cast (h ▸ hx_lt)
    omega
  let S : ℕ → ℝ → ℝ := fun N y ↦
    2 * ∑ n ∈ Finset.Icc 1 N,
      (-1 : ℝ) ^ (n - 1) *
        ((ascPochhammer ℝ n).eval y / (ascPochhammer ℝ n).eval (1 - y)) *
        (1 / (n : ℝ) ^ (2 * r + 1))
  have hscale_unif : ∀ {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ},
      TendstoUniformlyOn F f Filter.atTop (Set.Icc u v) → ∀ c : ℝ,
      TendstoUniformlyOn (fun N y ↦ c * F N y) (fun y ↦ c * f y) Filter.atTop (Set.Icc u v) := by
    intro F f h c
    by_cases hc : c = 0
    · subst hc
      simpa using (tendsto_const_nhds (x := (0 : ℝ))).tendstoUniformlyOn_const (Set.Icc u v)
    · rw [Metric.tendstoUniformlyOn_iff] at h ⊢
      intro ε hε
      filter_upwards [h (ε / |c|) (div_pos hε (abs_pos.mpr hc))] with N hN y hy
      rw [Real.dist_eq, ← mul_sub, abs_mul]
      exact (mul_lt_mul_of_pos_left (hN y hy) (abs_pos.mpr hc)).trans_eq
        (mul_div_cancel₀ _ (abs_pos.mpr hc).ne')
  have hex_unif : ∀ j : ℕ, ∃ L_j : ℝ → ℝ,
      TendstoUniformlyOn (fun N y ↦ iteratedDeriv j (S N) y) L_j Filter.atTop (Set.Icc u v) := by
    intro j
    choose L_p hL_p using fun p : ℕ × ℕ ↦
      tendstoUniformlyOn_theorem42_partialSums huv hv1 hIcc r p.1 p.2
    refine ⟨fun y ↦ (j.factorial : ℝ) * (2 * ∑ p ∈ Finset.antidiagonal j, L_p p y), ?_⟩
    have hsum_unif : TendstoUniformlyOn
        (fun N y ↦ ∑ p ∈ Finset.antidiagonal j, ∑ n ∈ Finset.Icc (1 : ℕ) N,
          (-1 : ℝ) ^ (n - 1) / (n : ℝ) ^ (2 * r + 1) *
            ((ascPochhammer ℝ n).eval y / (ascPochhammer ℝ n).eval (1 - y)) *
            hurwitzHarmonic n (List.replicate p.1 1) y *
            hurwitzHarmonicStar n (List.replicate p.2 1) (1 - y))
        (fun y ↦ ∑ p ∈ Finset.antidiagonal j, L_p p y) Filter.atTop (Set.Icc u v) := by
      induction (Finset.antidiagonal j) using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact (tendsto_const_nhds (x := (0 : ℝ))).tendstoUniformlyOn_const (Set.Icc u v)
      | @insert p s hp ih =>
        simp_rw [Finset.sum_insert hp]
        exact (hL_p p).add ih
    have hscaled := hscale_unif (hscale_unif hsum_unif 2) (j.factorial : ℝ)
    refine hscaled.congr (Eventually.of_forall fun N y hy ↦ ?_)
    exact (iteratedDeriv_rhs_partialSum_eq j r N (hIcc y hy)).symm
  choose L hL_unif using hex_unif
  have hpoly_cd : ∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ ↦ (ascPochhammer ℝ n).eval z) := by
    intro n
    induction n with
    | zero => simp only [ascPochhammer_zero, eval_one]; exact contDiff_const
    | succ m ih =>
      simp_rw [ascPochhammer_succ_eval]; exact ih.mul (contDiff_id.add contDiff_const)
  have hS_smooth : ∀ (N j : ℕ) {y : ℝ}, y ∈ Set.Ioo u v →
      HasDerivAt (iteratedDeriv j (S N)) (iteratedDeriv (j + 1) (S N) y) y := by
    intro N j y hy
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (S N) y := by
      have hterm : ∀ n ∈ Finset.Icc 1 N, ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ ↦
          (-1 : ℝ) ^ (n - 1) *
            ((ascPochhammer ℝ n).eval z / (ascPochhammer ℝ n).eval (1 - z)) *
            (1 / (n : ℝ) ^ (2 * r + 1))) y := by
        intro n _
        have h1y_ne : (ascPochhammer ℝ n).eval (1 - y) ≠ 0 := by
          rw [ne_eq, ascPochhammer_eval_eq_zero_iff]; rintro ⟨l, _, hl⟩
          exact hIcc y (Set.Ioo_subset_Icc_self hy) ((l : ℤ) + 1) (by push_cast; linarith)
        exact (contDiffAt_const.mul ((hpoly_cd n).contDiffAt.div
          (((hpoly_cd n).comp (contDiff_const.sub contDiff_id)).contDiffAt) h1y_ne)).mul
          contDiffAt_const
      exact contDiffAt_const.mul (ContDiffAt.sum (s := Finset.Icc 1 N) hterm)
    have hcd_iter : ∀ m : ℕ, ContDiffAt ℝ (⊤ : ℕ∞) (iteratedDeriv m (S N)) y := by
      intro m
      induction m with
      | zero => simpa [iteratedDeriv_zero] using hcd
      | succ m ih => rw [iteratedDeriv_succ]; exact ih.derivWithin (by simp)
    rw [iteratedDeriv_succ]
    exact ((hcd_iter j).differentiableAt (by simp)).hasDerivAt
  have hL_deriv : ∀ (j : ℕ) {y : ℝ}, y ∈ Set.Ioo u v → HasDerivAt (L j) (L (j + 1) y) y := by
    intro j y hy
    exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo
      ((hL_unif (j + 1)).mono Set.Ioo_subset_Icc_self)
      (Eventually.of_forall fun N z hz ↦ hS_smooth N j hz)
      (fun z hz ↦ (hL_unif j).tendsto_at (Set.Ioo_subset_Icc_self hz)) hy
  have hL_iter : ∀ (j : ℕ) {y : ℝ}, y ∈ Set.Ioo u v → L j y = iteratedDeriv j (L 0) y := by
    intro j
    induction j with
    | zero => intro y _; rfl
    | succ m ih =>
      intro y hy
      have hev : L m =ᶠ[𝓝 y] iteratedDeriv m (L 0) := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz using ih hz
      rw [iteratedDeriv_succ, ← hev.deriv_eq]
      exact (hL_deriv m hy).deriv.symm
  let F_lhs : ℝ → ℝ := fun y ↦
    ∑' n : ℕ,
      ((ascPochhammer ℝ (n + 1)).eval y / (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ))) *
        MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2)
  have hL0_eq : L 0 =ᶠ[𝓝 a] F_lhs := by
    filter_upwards [Ioo_mem_nhds hua hav] with y hy
    have hy_Icc := Set.Ioo_subset_Icc_self hy
    have hy_lt1 : y < 1 := hy.2.trans hv1
    have h1 := (hL_unif 0).tendsto_at hy_Icc
    simp only [iteratedDeriv_zero] at h1
    exact tendsto_nhds_unique h1 (eq_hypergenfunction0_main_result3 r hy_lt1 (hIcc y hy_Icc))
  have hk_eq := hL_iter k (⟨hua, hav⟩ : a ∈ Set.Ioo u v)
  rw [hL0_eq.iteratedDeriv_eq k,
    iteratedDeriv_lhs_series_eq hv1 hIcc r k (⟨hua, hav⟩ : a ∈ Set.Ioo u v)] at hk_eq
  have hlim_k := ((hL_unif k).tendsto_at (Set.Ioo_subset_Icc_self ⟨hua, hav⟩)).congr fun N ↦
    iteratedDeriv_rhs_partialSum_eq k r N ha_int
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hlim_div := hlim_k.const_mul (k.factorial : ℝ)⁻¹
  rw [hk_eq, inv_mul_cancel_left₀ hk_ne] at hlim_div
  refine hlim_div.congr fun N ↦ ?_
  rw [inv_mul_cancel_left₀ hk_ne]

/-- **Corollary 4.3 (`\label{Hypergenfunvtion0-main-resut-import-cor}`,
Eq. `\eqref{Hypergenfunvtion0-main-resut-import-cor}`)**:
for all integers $k, r \ge 0$,
$$\sum_{n=1}^\infty \frac{\binom{2n}{n}}{n 4^n}\,\zeta_n^\star(\{2\}_r)\,t_n(\{1\}_k) =
  2 \sum_{i + j = k,\, i, j \ge 0} \sum_{n=1}^\infty \frac{(-1)^{n-1}}{n^{2r + 1}}
    t_n(\{1\}_i)\,t_n^\star(\{1\}_j),$$
where each inner alternating series is interpreted as the limit of its partial sums. -/
theorem corollary_4_3 (k r : ℕ) :
    Filter.Tendsto
      (fun N : ℕ ↦ 2 * ∑ p ∈ Finset.antidiagonal k, ∑ n ∈ Finset.Icc 1 N,
        ((-1 : ℝ) ^ (n - 1) / (n : ℝ) ^ (2 * r + 1)) *
          tHarmonic n (List.replicate p.1 1) *
          tHarmonicStar n (List.replicate p.2 1))
      Filter.atTop
      (𝓝 (∑' n : ℕ,
        (Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ)) *
          MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate r 2) *
          tHarmonic (n + 1) (List.replicate k 1))) := by
  have hhalf_int : ∀ m : ℤ, (1 / 2 : ℝ) ≠ m := fun m h ↦ by
    have h2 : (1 : ℤ) = 2 * m := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (m : ℝ))
    omega
  have h42 := theorem_4_2 k r (a := 1 / 2) (by norm_num) hhalf_int
  have hpoch_one : ∀ n : ℕ,
      (ascPochhammer ℝ n).eval (1 / 2 : ℝ) / (ascPochhammer ℝ n).eval (1 - (1 / 2 : ℝ)) = 1 := by
    intro n
    have h12 : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
    have hp_pos : 0 < (ascPochhammer ℝ n).eval (1 / 2 : ℝ) := by
      induction n with
      | zero => simp
      | succ m ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)
    rw [h12, div_self hp_pos.ne']
  have hcb_eq : ∀ n : ℕ,
      (ascPochhammer ℝ (n + 1)).eval (1 / 2 : ℝ) / (((n + 1)! : ℝ) * ((n + 1 : ℕ) : ℝ)) =
        Real.centralBinomHalf (n + 1) / ((n + 1 : ℕ) : ℝ) := fun n ↦ by
    rw [Real.centralBinomHalf_eq_ascPochhammer_div_factorial, div_div]
  simp_rw [hpoch_one, hcb_eq, ← tHarmonic_eq_hurwitzHarmonic,
    show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, ← tHarmonicStar_eq_hurwitzHarmonicStar,
    mul_one] at h42
  exact h42

end TheoremFourTwo

end Papers.arxiv_2510_09052
