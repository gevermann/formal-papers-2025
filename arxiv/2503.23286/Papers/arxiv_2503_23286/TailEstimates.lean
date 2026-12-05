module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "Diophantine approximation of
   multiple zeta-star values", arXiv:2503.23286, https://arxiv.org/abs/2503.23286. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23286.OrderIsomorphism

import PaperLib.NumberTheory.MultipleZeta.ArakawaKaneko
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Tail Estimates for Multiple Zeta-Star Values

This module formalizes, under standard Lean axioms, the Ohno--Wakabayashi evaluation
$\zeta^\star(2, \{1\}^{p-1}) = p\zeta(p + 1)$ and Lemmas `\label{<}`, and
`\label{mzv}` from Section 3 (`lines 359–532`) of Jiangtao Li, *Diophantine approximation of
multiple zeta-star values* (`arXiv:2503.23286`).

## Main declarations

- `Papers.arxiv_2503_23286.multipleZetaStar_two_cons_replicate_one`,
  `Papers.arxiv_2503_23286.le_multipleZetaStar_two_cons_replicate_one`:
  $\zeta^\star(2, \{1\}^{p-1}) = p\zeta(p + 1)$ and $p \le \zeta^\star(2, \{1\}^{p-1})$
  (`line 368`).
- `Papers.arxiv_2503_23286.three_fourths_lt_unsignedZetaStarFrom_two_cons_replicate_one`,
  `Papers.arxiv_2503_23286.unsignedZetaStarFrom_two_cons_replicate_one_lt_one`,
  `Papers.arxiv_2503_23286.unsignedZetaStarFrom_two_cons_replicate_one_bounds`,
  `Papers.arxiv_2503_23286.not_gt_tailDiff_step_two_two`,
  `Papers.arxiv_2503_23286.tailDiff_step_ge_of_three_le`:
  Lemma `\label{<}` (`lines 359–386`), together with the $(n, p) = (2, 2)$ counterexample and
  $p \ge 3$ repair for the intermediate inequality at `line 380`.
- `Papers.arxiv_2503_23286.decrementHead`,
  `Papers.arxiv_2503_23286.msv_term_eq_of_head_eq_two`,
  `Papers.arxiv_2503_23286.msv_term_lt_of_two_lt_head`: Lemma `\label{msv}` (`lines 389–487`).
- `Papers.arxiv_2503_23286.unsignedZetaStarFrom_append_one_one_lt`:
  Lemma `\label{mzv}` (`lines 490–532`).

## Source correspondence

Corresponds to Section 3 (`lines 359–532`) of
`Diophantine_approximation_of_multiple_zeta-star_values.tex`:
- **Ohno--Wakabayashi formula (`line 368`)**: `multipleZetaStar_two_cons_replicate_one`,
  `le_multipleZetaStar_two_cons_replicate_one`.
- **Lemma `\label{<}` (`lines 359–386`)**: `unsignedZetaStarFrom_two_cons_replicate_one_bounds`,
  `not_gt_tailDiff_step_two_two`, `tailDiff_step_ge_of_three_le`.
- **Lemma `\label{msv}` (`lines 389–487`)**: `msv_term_eq_of_head_eq_two`,
  `msv_term_lt_of_two_lt_head`.
- **Lemma `\label{mzv}` (`lines 490–532`)**: `unsignedZetaStarFrom_append_one_one_lt`.

## Formalization Notes

In the proof of Lemma `\label{<}` (`line 380`), the displayed termwise inequality
$\frac{n(p-1)-p}{n^{p+1}} > \frac{np-(p+1)}{n^{p+2}}$ for $n, p \ge 2$ fails at $(n, p) = (2, 2)$
(`not_gt_tailDiff_step_two_two`, where $0 < 1/16$ is false, and at $(n, p) = (2, 3)$ where both
sides equal $1/16$). It holds non-strictly for all $p \ge 3$ and $n \ge 2$
(`tailDiff_step_ge_of_three_le`), and Lemma `\label{<}` itself holds for all $p \ge 2$.
-/

public section

namespace Papers.arxiv_2503_23286

open Filter Finset MeasureTheory Set
open scoped Topology Nat

section OhnoWakabayashi

private lemma summable_one_div_add_one_pow {q : ℕ} (hq : 2 ≤ q) :
    Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ q)) := by
  simpa only [Function.comp_def, one_div, Nat.cast_add, Nat.cast_one] using
    ((Real.summable_nat_pow_inv (p := q)).mpr (by omega)).comp_injective (add_left_injective 1)

private lemma pow_mul_exp_neg_mul_eq (k : ℕ) {b : ℝ} (hb : 0 < b) (u : ℝ) :
    u ^ k * Real.exp (-(b * u)) = (b ^ k)⁻¹ * (Real.exp (-(b * u)) * (b * u) ^ k) := by
  rw [mul_pow, ← mul_assoc, mul_comm ((b ^ k)⁻¹), mul_assoc,
    inv_mul_cancel_left₀ (pow_ne_zero k hb.ne'), mul_comm]

private lemma integrableOn_Ioi_pow_mul_exp_neg_mul (k : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ u ^ k * Real.exp (-(b * u))) (Ioi 0) := by
  have hgamma : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ k) (Ioi 0) := by
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using
      Real.GammaIntegral_convergent (s := (k : ℝ) + 1) (by positivity)
  have hc := (integrableOn_Ioi_comp_mul_left_iff (fun x : ℝ ↦ Real.exp (-x) * x ^ k) 0 hb).mpr
  rw [mul_zero] at hc
  exact IntegrableOn.congr_fun ((hc hgamma).const_mul ((b ^ k)⁻¹))
    (fun u _ ↦ (pow_mul_exp_neg_mul_eq k hb u).symm) measurableSet_Ioi

private lemma integral_Ioi_pow_mul_exp_neg_mul (k : ℕ) {b : ℝ} (hb : 0 < b) :
    (∫ u in Ioi (0 : ℝ), u ^ k * Real.exp (-(b * u))) = (k ! : ℝ) / b ^ (k + 1) := by
  have hg := Real.Gamma_eq_integral (s := (k : ℝ) + 1) (by positivity)
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial] at hg; simp_rw [Real.rpow_natCast] at hg
  rw [setIntegral_congr_fun measurableSet_Ioi (fun u _ ↦ pow_mul_exp_neg_mul_eq k hb u),
    MeasureTheory.integral_const_mul,
    MeasureTheory.integral_comp_mul_left_Ioi (fun x : ℝ ↦ Real.exp (-x) * x ^ k) 0 hb,
    mul_zero, smul_eq_mul, ← hg, pow_succ, div_eq_mul_inv, mul_inv]; ring

/-- For $p \ge 1$, $\zeta^\star(2, \{1\}^{p-1}) = p\zeta(p + 1)$. -/
theorem multipleZetaStar_two_cons_replicate_one {p : ℕ} (hp : 1 ≤ p) :
    MultipleZeta.multipleZetaStar (2 :: List.replicate (p - 1) 1) =
      (p : ℝ) * MultipleZeta.multipleZeta [p + 1] := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, p = r + 1 := ⟨p - 1, (Nat.sub_add_cancel hp).symm⟩
  have hak := MultipleZeta.arakawaKanekoZeta_nat (k := 1) (m := r + 1) le_rfl (by omega)
  rw [Nat.add_sub_cancel] at hak ⊢
  rw [← hak, MultipleZeta.arakawaKanekoZeta_def,
    show ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 by push_cast; rfl,
    Real.Gamma_nat_eq_factorial r, add_sub_cancel_right]
  let G : ℕ → ℝ → ℝ := fun n t ↦ t ^ (r + 1) * Real.exp (-((n + 1 : ℝ) * t))
  have hcongr : EqOn
      (fun t : ℝ ↦ t ^ (r : ℝ) / (Real.exp t - 1) * MultipleZeta.polylog 1 (1 - Real.exp (-t)))
      (fun t : ℝ ↦ ∑' n : ℕ, G n t) (Ioi 0) := fun t ht ↦ by
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hsub : 1 - Real.exp (-t) = (Real.exp t - 1) * Real.exp (-t) := by
      rw [sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hdiv : 1 / (Real.exp t - 1) = Real.exp (-t) * (1 - Real.exp (-t))⁻¹ := by
      rw [hsub, mul_inv, ← mul_assoc, mul_comm (Real.exp (-t)) (Real.exp t - 1)⁻¹,
        mul_assoc, mul_inv_cancel₀ hexp_pos.ne', mul_one, one_div]
    dsimp only [G]
    rw [Real.rpow_natCast, MultipleZeta.polylog_one_one_sub_exp_neg ht0.le, div_mul_eq_mul_div,
      mul_comm (t ^ r) t, ← pow_succ', ← mul_one_div, hdiv,
      ← tsum_geometric_of_lt_one hexp_pos.le (Real.exp_lt_one_iff.mpr (by linarith)),
      ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [← mul_assoc, mul_assoc (t ^ (r + 1)), ← pow_succ', ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have hG_int : ∀ n : ℕ, IntegrableOn (G n) (Ioi 0) :=
    fun n ↦ integrableOn_Ioi_pow_mul_exp_neg_mul (r + 1) (by positivity)
  have hterm : (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), G n t) =
      fun n : ℕ ↦ ((r + 1)! : ℝ) * (1 / ((n + 1 : ℝ) ^ (r + 2))) := funext fun n ↦ by
    rw [integral_Ioi_pow_mul_exp_neg_mul (r + 1) (by positivity), mul_one_div]
  have hG_sum : Summable fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖G n t‖ := by
    have hnorm : ∀ n : ℕ, (∫ t in Ioi (0 : ℝ), ‖G n t‖) = ∫ t in Ioi (0 : ℝ), G n t := fun n ↦
      setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
        Real.norm_of_nonneg (mul_nonneg (pow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le)
    simp_rw [hnorm, hterm]; exact (summable_one_div_add_one_pow (by omega)).mul_left _
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum,
    hterm, tsum_mul_left, ← MultipleZeta.multipleZeta_singleton (r + 2),
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r) : (r ! : ℝ) ≠ 0)]

/-- For $p \ge 1$, $p \le \zeta^\star(2, \{1\}^{p-1})$. -/
theorem le_multipleZetaStar_two_cons_replicate_one {p : ℕ} (hp : 1 ≤ p) :
    (p : ℝ) ≤ MultipleZeta.multipleZetaStar (2 :: List.replicate (p - 1) 1) := by
  rw [multipleZetaStar_two_cons_replicate_one hp]
  have h1 : (1 : ℝ) ≤ MultipleZeta.multipleZeta [p + 1] := by
    rw [MultipleZeta.multipleZeta_singleton]
    exact le_trans (by simp : (1 : ℝ) ≤ 1 / (((0 : ℕ) + 1 : ℝ) ^ (p + 1)))
      ((summable_one_div_add_one_pow (by omega)).le_tsum 0 fun _ _ ↦ by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) p]

end OhnoWakabayashi

section TailBounds

private noncomputable def tailDiffTerm (p k : ℕ) : ℝ :=
  (((k : ℝ) + 2) * ((p : ℝ) - 1) - (p : ℝ)) / ((k : ℝ) + 2) ^ (p + 1)

private lemma summable_one_div_add_two_pow {q : ℕ} (hq : 2 ≤ q) :
    Summable (fun k : ℕ ↦ 1 / (((k : ℝ) + 2) ^ q)) :=
  ((summable_one_div_add_one_pow hq).comp_injective (add_left_injective 1)).congr fun k ↦ by
    dsimp only [Function.comp_def]; congr 2; push_cast; ring

private lemma multipleZeta_singleton_eq_one_add_tsum {q : ℕ} (hq : 2 ≤ q) :
    MultipleZeta.multipleZeta [q] = 1 + ∑' k : ℕ, 1 / (((k : ℝ) + 2) ^ q) := by
  rw [MultipleZeta.multipleZeta_singleton, (summable_one_div_add_one_pow hq).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, one_pow, div_one]
  exact congrArg (1 + ·) (tsum_congr fun k ↦ by congr 2; push_cast; ring)

private lemma tailDiffTerm_eq_sub (p k : ℕ) :
    tailDiffTerm p k = ((p : ℝ) - 1) * (1 / (((k : ℝ) + 2) ^ p)) -
      (p : ℝ) * (1 / (((k : ℝ) + 2) ^ (p + 1))) := by
  dsimp only [tailDiffTerm]; rw [pow_succ ((k : ℝ) + 2) p]
  field_simp [(by positivity : (k : ℝ) + 2 ≠ 0)]

private lemma summable_tailDiffTerm {p : ℕ} (hp : 2 ≤ p) : Summable (tailDiffTerm p) := by
  rw [funext (tailDiffTerm_eq_sub p)]
  exact ((summable_one_div_add_two_pow hp).mul_left _).sub
    ((summable_one_div_add_two_pow (by omega)).mul_left _)

private lemma unsignedZetaStarFrom_two_cons_replicate_eq_one_sub {p : ℕ} (hp : 2 ≤ p) :
    MultipleZeta.unsignedZetaStarFrom 2 (2 :: List.replicate (p - 1) 1) =
      1 - ∑' k : ℕ, tailDiffTerm p k := by
  have hrep : 2 :: List.replicate (p - 1) 1 = (2 :: List.replicate (p - 2) 1) ++ [1] := by
    rw [show p - 1 = (p - 2) + 1 by omega, List.replicate_succ', List.cons_append]
  have hadm : IsAdmissibleIndex (2 :: List.replicate (p - 2) 1) :=
    (isAdmissibleIndex_cons_iff _ _).mpr ⟨le_rfl, fun _ hx ↦ by rw [List.eq_of_mem_replicate hx]⟩
  have hsub := multipleZetaStar_append_singleton_sub hadm le_rfl
  rw [← hrep] at hsub
  rw [← hsub, multipleZetaStar_two_cons_replicate_one (by omega),
    show p - 2 = (p - 1) - 1 by omega,
    multipleZetaStar_two_cons_replicate_one (p := p - 1) (by omega),
    show p - 1 + 1 = p by omega, Nat.cast_sub (by omega), Nat.cast_one,
    multipleZeta_singleton_eq_one_add_tsum (by omega), multipleZeta_singleton_eq_one_add_tsum hp]
  have hs1 := (summable_one_div_add_two_pow hp).mul_left ((p : ℝ) - 1)
  have hs2 := (summable_one_div_add_two_pow (q := p + 1) (by omega)).mul_left (p : ℝ)
  simp_rw [tailDiffTerm_eq_sub, hs1.tsum_sub hs2, tsum_mul_left]; ring

private lemma tailDiffTerm_le_three {p : ℕ} (hp : 3 ≤ p) (k : ℕ) :
    tailDiffTerm p k ≤ tailDiffTerm 3 k := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, p = d + 3 := ⟨p - 3, (Nat.sub_add_cancel hp).symm⟩
  induction d with
  | zero => simp
  | succ d ih =>
    refine le_trans ?_ (ih (by omega))
    dsimp only [tailDiffTerm]
    set x : ℝ := (k : ℝ) + 2; set q : ℝ := ((d + 3 : ℕ) : ℝ)
    have hx_ge : (2 : ℝ) ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hq_ge : (3 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr (by omega)
    rw [Nat.cast_add (d + 3) 1, Nat.cast_one, add_sub_cancel_right]
    have hrew : (x * (q - 1) - q) / x ^ (d + 3 + 1) - (x * q - (q + 1)) / x ^ (d + 3 + 1 + 1) =
        (x - 1) * ((q - 1) * x - (q + 1)) / x ^ (d + 3 + 1 + 1) := by
      rw [pow_succ x (d + 3 + 1)]; field_simp [(by linarith : x ≠ 0)]; ring
    linarith [div_nonneg (a := (x - 1) * ((q - 1) * x - (q + 1))) (b := x ^ (d + 3 + 1 + 1))
      (mul_nonneg (by linarith) (by nlinarith)) (by positivity)]

private lemma tsum_tailDiffTerm_three_lt : (∑' k : ℕ, tailDiffTerm 3 k) < 1 / 4 := by
  have hsum3 := summable_tailDiffTerm (p := 3) (by decide)
  rw [← hsum3.sum_add_tsum_nat_add 2]
  have hmaj : HasSum (fun j : ℕ ↦ (1 / 2 : ℝ) * (1 / (((j : ℝ) + 4) * ((j : ℝ) + 5))))
      ((1 / 2) * (1 / 4)) :=
    ((hasSum_one_div_add_mul_add_one (x := 4) (by norm_num)).congr_fun
      fun _ ↦ by ring_nf).mul_left (1 / 2)
  have hle : ∀ j : ℕ, tailDiffTerm 3 (j + 2) ≤
      (1 / 2) * (1 / (((j : ℝ) + 4) * ((j : ℝ) + 5))) := fun j ↦ by
    dsimp only [tailDiffTerm]; push_cast
    rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg]
    ring_nf; positivity
  have htsum_le := (hsum3.comp_injective (add_left_injective 2)).tsum_le_tsum hle hmaj.summable
  rw [hmaj.tsum_eq] at htsum_le
  have hfin : (∑ k ∈ Finset.range 2, tailDiffTerm 3 k) < 1 / 4 - (1 / 2) * (1 / 4) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, tailDiffTerm]; norm_num
  linarith

private lemma tsum_tailDiffTerm_two_lt : (∑' k : ℕ, tailDiffTerm 2 k) < 1 / 4 := by
  have hsum2 := summable_tailDiffTerm le_rfl
  rw [← hsum2.sum_add_tsum_nat_add 7]
  have hmaj : HasSum (fun j : ℕ ↦ 1 / (((j : ℝ) + 9) * ((j : ℝ) + 10))) (1 / 9) :=
    (hasSum_one_div_add_mul_add_one (x := 9) (by norm_num)).congr_fun fun _ ↦ by ring_nf
  have hle : ∀ j : ℕ, tailDiffTerm 2 (j + 7) ≤ 1 / (((j : ℝ) + 9) * ((j : ℝ) + 10)) := fun j ↦ by
    dsimp only [tailDiffTerm]; push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg]; ring_nf; positivity
  have htsum_le := (hsum2.comp_injective (add_left_injective 7)).tsum_le_tsum hle hmaj.summable
  rw [hmaj.tsum_eq] at htsum_le
  have hfin : (∑ k ∈ Finset.range 7, tailDiffTerm 2 k) < 1 / 4 - 1 / 9 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, tailDiffTerm]; norm_num
  linarith

/-- Lemma `\label{<}` (lower bound): for $p \ge 2$,
$\frac{3}{4} < \sum_{n_1 \ge \cdots \ge n_p \ge 2} \frac{1}{n_1^2 n_2 \cdots n_p}$. -/
theorem three_fourths_lt_unsignedZetaStarFrom_two_cons_replicate_one {p : ℕ} (hp : 2 ≤ p) :
    3 / 4 < MultipleZeta.unsignedZetaStarFrom 2 (2 :: List.replicate (p - 1) 1) := by
  rw [unsignedZetaStarFrom_two_cons_replicate_eq_one_sub hp]
  by_cases hp2 : p = 2
  · subst hp2; linarith [tsum_tailDiffTerm_two_lt]
  · linarith [(summable_tailDiffTerm hp).tsum_le_tsum (tailDiffTerm_le_three (by omega))
      (summable_tailDiffTerm (by decide)), tsum_tailDiffTerm_three_lt]

/-- Lemma `\label{<}` (upper bound): for $p \ge 2$,
$\sum_{n_1 \ge \cdots \ge n_p \ge 2} \frac{1}{n_1^2 n_2 \cdots n_p} < 1$. -/
theorem unsignedZetaStarFrom_two_cons_replicate_one_lt_one {p : ℕ} (hp : 2 ≤ p) :
    MultipleZeta.unsignedZetaStarFrom 2 (2 :: List.replicate (p - 1) 1) < 1 := by
  rw [unsignedZetaStarFrom_two_cons_replicate_eq_one_sub hp]
  have hp' : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
  have hpos : 0 < tailDiffTerm p 1 := div_pos (by push_cast; linarith) (by positivity)
  have hle : tailDiffTerm p 1 ≤ ∑' k : ℕ, tailDiffTerm p k :=
    (summable_tailDiffTerm hp).le_tsum 1 fun k _ ↦
      div_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  linarith

/-- Lemma `\label{<}`: for $p \ge 2$,
$\frac{3}{4} < \sum_{n_1 \ge \cdots \ge n_p \ge 2} \frac{1}{n_1^2 n_2 \cdots n_p} < 1$. -/
theorem unsignedZetaStarFrom_two_cons_replicate_one_bounds {p : ℕ} (hp : 2 ≤ p) :
    3 / 4 < MultipleZeta.unsignedZetaStarFrom 2 (2 :: List.replicate (p - 1) 1) ∧
      MultipleZeta.unsignedZetaStarFrom 2 (2 :: List.replicate (p - 1) 1) < 1 :=
  ⟨three_fourths_lt_unsignedZetaStarFrom_two_cons_replicate_one hp,
    unsignedZetaStarFrom_two_cons_replicate_one_lt_one hp⟩

/-- Counterexample to the displayed intermediate inequality at `line 380` when $n = 2, p = 2$:
$\frac{n(p - 1) - p}{n^{p + 1}} = 0$ whereas $\frac{n p - (p + 1)}{n^{p + 2}} = \frac{1}{16}$. -/
theorem not_gt_tailDiff_step_two_two :
    ¬ (((2 : ℝ) * ((2 : ℝ) - 1) - (2 : ℝ)) / (2 : ℝ) ^ (2 + 1) >
      ((2 : ℝ) * (2 : ℝ) - ((2 : ℝ) + 1)) / (2 : ℝ) ^ (2 + 2)) := by
  norm_num

/-- Repaired non-strict form of the intermediate inequality at `line 380`: for all $n \ge 2$ and
$p \ge 3$, $\frac{n p - (p + 1)}{n^{p + 2}} \le \frac{n(p - 1) - p}{n^{p + 1}}$. -/
theorem tailDiff_step_ge_of_three_le {n p : ℕ} (hn : 2 ≤ n) (hp : 3 ≤ p) :
    ((n : ℝ) * (p : ℝ) - ((p : ℝ) + 1)) / (n : ℝ) ^ (p + 2) ≤
      ((n : ℝ) * ((p : ℝ) - 1) - (p : ℝ)) / (n : ℝ) ^ (p + 1) := by
  set x : ℝ := (n : ℝ)
  set q : ℝ := (p : ℝ)
  have hx_ge : (2 : ℝ) ≤ x := Nat.ofNat_le_cast.mpr hn
  have hq_ge : (3 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr hp
  have hrew : (x * (q - 1) - q) / x ^ (p + 1) - (x * q - (q + 1)) / x ^ (p + 2) =
      (x - 1) * ((q - 1) * x - (q + 1)) / x ^ (p + 2) := by
    rw [show p + 2 = (p + 1) + 1 by omega, pow_succ x (p + 1)]
    field_simp [(by linarith : x ≠ 0)]; ring
  linarith [div_nonneg (a := (x - 1) * ((q - 1) * x - (q + 1))) (b := x ^ (p + 2))
    (mul_nonneg (by linarith) (by nlinarith)) (by positivity)]

end TailBounds

section MsvTermComparison

/-- Decrements the leading entry of an index tuple by $1$, mapping
$(k_1, k_2, \dots, k_r)$ to $(k_1 - 1, k_2, \dots, k_r)$. -/
@[expose] def decrementHead : List ℕ → List ℕ
  | [] => []
  | k₁ :: ks => (k₁ - 1) :: ks

/-- Explicit pattern-matching unfolding of `decrementHead`. -/
theorem decrementHead_def (s : List ℕ) :
    decrementHead s = match s with | [] => [] | k₁ :: ks => (k₁ - 1) :: ks := by
  cases s <;> rfl

/-- `decrementHead` sends the empty tuple to `[]`. -/
@[simp, grind =]
theorem decrementHead_nil : decrementHead [] = [] := rfl

/-- `decrementHead` decrements the head of a nonempty tuple `k₁ :: ks`. -/
@[simp, grind =]
theorem decrementHead_cons (k₁ : ℕ) (ks : List ℕ) :
    decrementHead (k₁ :: ks) = (k₁ - 1) :: ks := rfl

/-- `decrementHead` preserves list length. -/
@[simp, grind =]
theorem length_decrementHead (s : List ℕ) : (decrementHead s).length = s.length := by
  cases s <;> simp [decrementHead]

private noncomputable def msvLHS (s : List ℕ) (n : Fin (s.length + 2) → ℕ) : ℝ :=
  (∏ i : Fin s.length, 1 / ((n ⟨i.1, by omega⟩ : ℝ) ^ s[i])) *
    (1 / (n ⟨s.length, by omega⟩ : ℝ)) * (1 / (n ⟨s.length + 1, by omega⟩ : ℝ))

private noncomputable def msvRHS₁ (s : List ℕ) (n : Fin (s.length + 2) → ℕ) : ℝ :=
  (1 / (((n 0 : ℝ) + 1) * (n 0 : ℝ))) *
    (∏ i : Fin s.length,
      1 / ((n ⟨i.1 + 1, by omega⟩ : ℝ) ^ ((decrementHead s)[i.1]'(by simp)))) *
    (1 / (n ⟨s.length + 1, by omega⟩ : ℝ))

private noncomputable def msvRHS₂ (s : List ℕ) (n : Fin (s.length + 2) → ℕ) : ℝ :=
  (1 / (((n 0 : ℝ) + 2) * ((n 0 : ℝ) + 1) * (n 1 : ℝ))) *
    (∏ i : Fin s.length,
      1 / ((n ⟨i.1 + 2, by omega⟩ : ℝ) ^ ((decrementHead s)[i.1]'(by simp))))

private noncomputable def msvRatio (s : List ℕ) (y : Fin (s.length + 1) → ℝ) : ℝ :=
  ∏ i : Fin s.length, (y i.castSucc / y i.succ) ^ (((decrementHead s)[i.1]'(by simp)) - 1)

private noncomputable def msvDecProd (s : List ℕ) (x : Fin s.length → ℝ) : ℝ :=
  ∏ i : Fin s.length, 1 / (x i ^ ((decrementHead s)[i.1]'(by simp)))

private lemma one_le_getElem_decrementHead {s : List ℕ} (hs : IsAdmissibleIndex s)
    (i : Fin s.length) : 1 ≤ (decrementHead s)[i.1]'(by simp) := by
  rcases hs with ⟨k₁, ks, rfl, hk₁, hks⟩
  refine Fin.cases (by simp; omega) (fun j ↦ ?_) i
  simpa using hks ks[j.1] (List.getElem_mem _)

private lemma inv_head_mul_prod_decrementHead {s : List ℕ} (hs : IsAdmissibleIndex s)
    (x : Fin s.length → ℝ) :
    (1 / x ⟨0, hs.one_le_length⟩) * msvDecProd s x = ∏ i : Fin s.length, 1 / (x i ^ s[i]) := by
  cases s with
  | nil => exact (hs.ne_nil rfl).elim
  | cons k₁ ks =>
    have hk₁ : 2 ≤ k₁ := ((isAdmissibleIndex_cons_iff k₁ ks).mp hs).1
    dsimp only [msvDecProd, List.length_cons] at *
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, ← mul_assoc]; congr 1
    rw [show (⟨0, hs.one_le_length⟩ : Fin (ks.length + 1)) = 0 from rfl]
    simp only [Fin.val_zero, decrementHead_cons, List.getElem_cons_zero, Fin.getElem_fin]
    rw [one_div_mul_one_div, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k₁)]

private lemma msvDecProd_succ_eq {s : List ℕ} (hs : IsAdmissibleIndex s)
    (y : Fin (s.length + 1) → ℝ) (hy : ∀ j, 0 < y j) :
    msvDecProd s (fun i ↦ y i.succ) =
      y 0 * msvRatio s y * msvDecProd s (fun i ↦ y i.castSucc) * (1 / y (Fin.last s.length)) := by
  have hfactor : ∀ i : Fin s.length, 1 / (y i.succ ^ ((decrementHead s)[i.1]'(by simp))) =
      (y i.castSucc / y i.succ) ^ (((decrementHead s)[i.1]'(by simp)) - 1) *
        (1 / (y i.castSucc ^ (((decrementHead s)[i.1]'(by simp)) - 1)) * (1 / y i.succ)) :=
    fun i ↦ by
      conv_lhs => rw [← Nat.sub_add_cancel (one_le_getElem_decrementHead hs i), pow_succ]
      rw [div_pow]; field_simp [(hy i.castSucc).ne', (hy i.succ).ne']
  have hshift : (∏ i : Fin s.length, 1 / y i.succ) =
      y 0 * (∏ i : Fin s.length, 1 / y i.castSucc) * (1 / y (Fin.last s.length)) := by
    have h := (Fin.prod_univ_succ fun j : Fin (s.length + 1) ↦ 1 / y j).symm.trans
      (Fin.prod_univ_castSucc _)
    calc
      (∏ i : Fin s.length, 1 / y i.succ) = y 0 * ((1 / y 0) * ∏ i : Fin s.length, 1 / y i.succ) :=
        by field_simp [(hy 0).ne']
      _ = y 0 * (∏ i : Fin s.length, 1 / y i.castSucc) * (1 / y (Fin.last s.length)) := by
        rw [h]; ring
  have hcomb : (∏ i : Fin s.length,
        1 / (y i.castSucc ^ (((decrementHead s)[i.1]'(by simp)) - 1))) *
      (∏ i : Fin s.length, 1 / y i.castSucc) = msvDecProd s (fun i ↦ y i.castSucc) := by
    dsimp only [msvDecProd]; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [one_div_mul_one_div, ← pow_succ, Nat.sub_add_cancel (one_le_getElem_decrementHead hs i)]
  dsimp only [msvDecProd, msvRatio] at hcomb ⊢
  simp_rw [hfactor, Finset.prod_mul_distrib, hshift]
  set A := ∏ i : Fin s.length,
    (y i.castSucc / y i.succ) ^ (((decrementHead s)[i.1]'(by simp)) - 1)
  set B := ∏ i : Fin s.length, 1 / (y i.castSucc ^ (((decrementHead s)[i.1]'(by simp)) - 1))
  set C := ∏ i : Fin s.length, 1 / y i.castSucc
  rw [show A * (B * (y 0 * C * (1 / y (Fin.last s.length)))) =
      y 0 * A * (B * C) * (1 / y (Fin.last s.length)) by ring, hcomb]

private lemma msvDecProd_shift_one_eq {s : List ℕ} (hs : IsAdmissibleIndex s)
    {n : Fin (s.length + 2) → ℕ} (hn_ge : ∀ i, 2 ≤ n i) :
    msvDecProd s (fun i ↦ (n ⟨i.1 + 1, by omega⟩ : ℝ)) =
      (n 0 : ℝ) ^ 2 * msvRatio s (fun j ↦ (n ⟨j.1, by omega⟩ : ℝ)) *
        (∏ i : Fin s.length, 1 / ((n ⟨i.1, by omega⟩ : ℝ) ^ s[i])) *
        (1 / (n ⟨s.length, by omega⟩ : ℝ)) := by
  let y₁ : Fin (s.length + 1) → ℝ := fun j ↦ (n ⟨j.1, by omega⟩ : ℝ)
  have hy₁ : ∀ j, 0 < y₁ j := fun j ↦ Nat.cast_pos.mpr (by have := hn_ge ⟨j.1, by omega⟩; omega)
  have hn0_ne : (n 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn_ge 0; omega)
  have hdec0 : msvDecProd s (fun i ↦ (n ⟨i.1, by omega⟩ : ℝ)) =
      (n 0 : ℝ) * ∏ i : Fin s.length, 1 / ((n ⟨i.1, by omega⟩ : ℝ) ^ s[i]) := by
    rw [← inv_head_mul_prod_decrementHead hs (fun i ↦ (n ⟨i.1, by omega⟩ : ℝ))]
    change _ = (n 0 : ℝ) * ((1 / (n 0 : ℝ)) * _); field_simp [hn0_ne]
  change msvDecProd s (fun i ↦ y₁ i.succ) = _
  rw [msvDecProd_succ_eq hs y₁ hy₁]; dsimp only [y₁, Fin.val_castSucc, Fin.val_last]
  change (n 0 : ℝ) * _ * msvDecProd s (fun i ↦ (n ⟨i.1, by omega⟩ : ℝ)) * _ = _
  rw [hdec0]; ring

private lemma msv_rhs_add_eq {s : List ℕ} (hs : IsAdmissibleIndex s)
    {n : Fin (s.length + 2) → ℕ} (hn_ge : ∀ i, 2 ≤ n i) :
    msvRHS₁ s n + msvRHS₂ s n =
      (((n 0 : ℝ) / ((n 0 : ℝ) + 1)) * msvRatio s (fun j ↦ (n ⟨j.1, by omega⟩ : ℝ)) +
        ((n 0 : ℝ) ^ 2 / (((n 0 : ℝ) + 2) * ((n 0 : ℝ) + 1))) *
          msvRatio s (fun j ↦ (n ⟨j.1 + 1, by omega⟩ : ℝ)) *
          msvRatio s (fun j ↦ (n ⟨j.1, by omega⟩ : ℝ))) * msvLHS s n := by
  let y₂ : Fin (s.length + 1) → ℝ := fun j ↦ (n ⟨j.1 + 1, by omega⟩ : ℝ)
  have hy₂ : ∀ j, 0 < y₂ j := fun j ↦
    Nat.cast_pos.mpr (by have := hn_ge ⟨j.1 + 1, by omega⟩; omega)
  have hy2_0 : y₂ 0 = (n 1 : ℝ) := congrArg (fun idx ↦ (n idx : ℝ))
    (Fin.ext (Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.zero_lt_succ s.length)))).symm
  have hn0_ne : (n 0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn_ge 0; omega)
  have hn1_ne : (n 1 : ℝ) ≠ 0 := hy2_0 ▸ (hy₂ 0).ne'
  have hadd1 : (n 0 : ℝ) + 1 ≠ 0 := by positivity
  have hadd2 : (n 0 : ℝ) + 2 ≠ 0 := by positivity
  have hr1 : msvRHS₁ s n = ((n 0 : ℝ) / ((n 0 : ℝ) + 1)) *
      msvRatio s (fun j ↦ (n ⟨j.1, by omega⟩ : ℝ)) * msvLHS s n := by
    change (1 / (((n 0 : ℝ) + 1) * (n 0 : ℝ))) *
      msvDecProd s (fun i ↦ (n ⟨i.1 + 1, by omega⟩ : ℝ)) *
      (1 / (n ⟨s.length + 1, by omega⟩ : ℝ)) = _
    rw [msvDecProd_shift_one_eq hs hn_ge]; dsimp only [msvLHS]; field_simp [hn0_ne, hadd1]
  have hr2 : msvRHS₂ s n = ((n 0 : ℝ) ^ 2 / (((n 0 : ℝ) + 2) * ((n 0 : ℝ) + 1))) *
      msvRatio s (fun j ↦ (n ⟨j.1 + 1, by omega⟩ : ℝ)) *
      msvRatio s (fun j ↦ (n ⟨j.1, by omega⟩ : ℝ)) * msvLHS s n := by
    change (1 / (((n 0 : ℝ) + 2) * ((n 0 : ℝ) + 1) * (n 1 : ℝ))) *
      msvDecProd s (fun i ↦ y₂ i.succ) = _
    rw [msvDecProd_succ_eq hs y₂ hy₂, hy2_0]; dsimp only [y₂, Fin.val_castSucc, Fin.val_last]
    rw [msvDecProd_shift_one_eq hs hn_ge]; dsimp only [msvLHS]; field_simp [hn1_ne, hadd1, hadd2]
  rw [hr1, hr2]; ring

/-- Lemma `\label{msv}`(i): for $s = (k_1, \dots, k_r) \in \mathcal{S}$ and
$n_1 \ge \cdots \ge n_{r+2} \ge 2$ with $n_1 = 2$, equality holds between the MZV star tail term
and the sum of the two telescoped terms. -/
theorem msv_term_eq_of_head_eq_two {s : List ℕ} (hs : IsAdmissibleIndex s)
    {n : Fin (s.length + 2) → ℕ} (hn_anti : Antitone n) (hn_ge : ∀ i, 2 ≤ n i)
    (hn0 : n 0 = 2) :
    (∏ i : Fin s.length, 1 / ((n ⟨i.1, by omega⟩ : ℝ) ^ s[i])) *
        (1 / (n ⟨s.length, by omega⟩ : ℝ)) *
        (1 / (n ⟨s.length + 1, by omega⟩ : ℝ)) =
      (1 / (((n 0 : ℝ) + 1) * (n 0 : ℝ))) *
          (∏ i : Fin s.length,
            1 / ((n ⟨i.1 + 1, by omega⟩ : ℝ) ^ ((decrementHead s)[i.1]'(by simp)))) *
          (1 / (n ⟨s.length + 1, by omega⟩ : ℝ)) +
        (1 / (((n 0 : ℝ) + 2) * ((n 0 : ℝ) + 1) * (n 1 : ℝ))) *
          (∏ i : Fin s.length,
            1 / ((n ⟨i.1 + 2, by omega⟩ : ℝ) ^ ((decrementHead s)[i.1]'(by simp)))) := by
  change msvLHS s n = msvRHS₁ s n + msvRHS₂ s n
  have hn_const : ∀ j : Fin (s.length + 2), (n j : ℝ) = 2 := fun j ↦ by
    exact_mod_cast (by have := hn_anti (Fin.zero_le j); have := hn_ge j; omega : n j = 2)
  have hconst : msvRatio s (fun _ ↦ (2 : ℝ)) = 1 := Finset.prod_eq_one fun _ _ ↦ by norm_num
  rw [msv_rhs_add_eq hs hn_ge, show (fun j : Fin (s.length + 1) ↦ (n ⟨j.1, by omega⟩ : ℝ)) =
      fun _ ↦ 2 from funext fun _ ↦ hn_const _,
    show (fun j : Fin (s.length + 1) ↦ (n ⟨j.1 + 1, by omega⟩ : ℝ)) =
      fun _ ↦ 2 from funext fun _ ↦ hn_const _, hconst, hn0]
  push_cast; ring

/-- Lemma `\label{msv}`(ii): for $s = (k_1, \dots, k_r) \in \mathcal{S}$ and
$n_1 \ge \cdots \ge n_{r+2} \ge 2$ with $n_1 > 2$, strict inequality holds between the MZV star
tail term and the sum of the two telescoped terms. -/
theorem msv_term_lt_of_two_lt_head {s : List ℕ} (hs : IsAdmissibleIndex s)
    {n : Fin (s.length + 2) → ℕ} (hn_anti : Antitone n) (hn_ge : ∀ i, 2 ≤ n i)
    (hn0 : 2 < n 0) :
    (∏ i : Fin s.length, 1 / ((n ⟨i.1, by omega⟩ : ℝ) ^ s[i])) *
        (1 / (n ⟨s.length, by omega⟩ : ℝ)) *
        (1 / (n ⟨s.length + 1, by omega⟩ : ℝ)) <
      (1 / (((n 0 : ℝ) + 1) * (n 0 : ℝ))) *
          (∏ i : Fin s.length,
            1 / ((n ⟨i.1 + 1, by omega⟩ : ℝ) ^ ((decrementHead s)[i.1]'(by simp)))) *
          (1 / (n ⟨s.length + 1, by omega⟩ : ℝ)) +
        (1 / (((n 0 : ℝ) + 2) * ((n 0 : ℝ) + 1) * (n 1 : ℝ))) *
          (∏ i : Fin s.length,
            1 / ((n ⟨i.1 + 2, by omega⟩ : ℝ) ^ ((decrementHead s)[i.1]'(by simp)))) := by
  change msvLHS s n < msvRHS₁ s n + msvRHS₂ s n
  rw [msv_rhs_add_eq hs hn_ge]
  have hpos_n : ∀ j : Fin (s.length + 2), 0 < (n j : ℝ) := fun j ↦
    Nat.cast_pos.mpr (by have := hn_ge j; omega)
  have hL_pos : 0 < msvLHS s n :=
    mul_pos (mul_pos (Finset.prod_pos fun _ _ ↦ div_pos zero_lt_one (pow_pos (hpos_n _) _))
      (one_div_pos.mpr (hpos_n _))) (one_div_pos.mpr (hpos_n _))
  have hratio : ∀ δ : ℕ, (hδ : δ ≤ 1) →
      1 ≤ msvRatio s (fun j ↦ (n ⟨j.1 + δ, by omega⟩ : ℝ)) := fun δ hδ ↦
    Finset.one_le_prod₀ fun i _ ↦ one_le_pow₀ ((one_le_div (hpos_n _)).mpr
      (Nat.cast_le.mpr (hn_anti (Fin.le_iff_val_le_val.mpr
        (by dsimp only [Fin.val_castSucc, Fin.val_succ]; omega)))))
  have hP1 : 1 ≤ msvRatio s (fun j ↦ (n ⟨j.1, by omega⟩ : ℝ)) := by
    simpa using hratio 0 (by omega)
  have hP2 : 1 ≤ msvRatio s (fun j ↦ (n ⟨j.1 + 1, by omega⟩ : ℝ)) := hratio 1 le_rfl
  have hn0_real : (2 : ℝ) < (n 0 : ℝ) := Nat.ofNat_lt_cast.mpr hn0
  have hcoef_gt : 1 < (n 0 : ℝ) / ((n 0 : ℝ) + 1) +
      (n 0 : ℝ) ^ 2 / (((n 0 : ℝ) + 2) * ((n 0 : ℝ) + 1)) := by
    rw [show (n 0 : ℝ) / ((n 0 : ℝ) + 1) + (n 0 : ℝ) ^ 2 / (((n 0 : ℝ) + 2) * ((n 0 : ℝ) + 1)) =
        (2 * (n 0 : ℝ)) / ((n 0 : ℝ) + 2) by field_simp [(by linarith : (n 0 : ℝ) + 1 ≠ 0),
          (by linarith : (n 0 : ℝ) + 2 ≠ 0)]; ring, one_lt_div (by linarith)]
    linarith
  have hb1 := le_mul_of_one_le_right (a := (n 0 : ℝ) / ((n 0 : ℝ) + 1)) (by positivity) hP1
  have hb2a := le_mul_of_one_le_right
    (a := (n 0 : ℝ) ^ 2 / (((n 0 : ℝ) + 2) * ((n 0 : ℝ) + 1))) (by positivity) hP2
  have hb2 := hb2a.trans (le_mul_of_one_le_right (lt_of_lt_of_le (by positivity) hb2a).le hP1)
  linarith [mul_lt_mul_of_pos_right (lt_of_lt_of_le hcoef_gt (add_le_add hb1 hb2)) hL_pos]

end MsvTermComparison

section MzvSeriesComparison

private def antitoneConsEquiv {m : ℕ} (hm : 1 ≤ m) :
    {n : Fin (m + 1) → ℕ // Antitone n} ≃ {t : Fin m → ℕ // Antitone t} × ℕ where
  toFun n :=
    (⟨fun i ↦ n.1 i.succ, fun _ _ hij ↦ n.2 (Fin.succ_le_succ_iff.mpr hij)⟩,
      n.1 0 - n.1 (Fin.succ ⟨0, hm⟩))
  invFun p :=
    ⟨Fin.cons (p.2 + p.1.1 ⟨0, hm⟩) p.1.1, fun i j ↦ by
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
      · exact le_rfl
      · simp only [Fin.cons_zero, Fin.cons_succ]
        have := p.1.2 (Fin.le_iff_val_le_val.mpr (Nat.zero_le j'.1) : (⟨0, hm⟩ : Fin m) ≤ j')
        omega
      · exact (Nat.not_succ_le_zero i'.1 hij).elim
      · simp only [Fin.cons_succ]; exact p.1.2 (Fin.succ_le_succ_iff.mp hij)⟩
  left_inv n := Subtype.ext (funext fun i ↦ Fin.cases
    (by simp only [Fin.cons_zero]; exact Nat.sub_add_cancel (n.2 (Fin.zero_le _)))
    (fun _ ↦ rfl) i)
  right_inv p := Prod.ext (Subtype.ext (funext fun _ ↦ rfl))
    (by simp only [Fin.cons_zero, Fin.cons_succ, Nat.add_sub_cancel])

private noncomputable def antitoneStep {m : ℕ} (c : ℕ) (w : {t : Fin m → ℕ // Antitone t} → ℝ)
    (n : {n : Fin (m + 1) → ℕ // Antitone n}) : ℝ :=
  (1 / ((((n.1 0 + c : ℕ) : ℝ) + 1) * ((n.1 0 + c : ℕ) : ℝ))) *
    w ⟨fun i ↦ n.1 i.succ, fun _ _ hij ↦ n.2 (Fin.succ_le_succ_iff.mpr hij)⟩

private lemma summable_and_tsum_antitoneCons {m c : ℕ} (hm : 1 ≤ m) (hc : 1 ≤ c)
    (w : {t : Fin m → ℕ // Antitone t} → ℝ) (hw_nonneg : ∀ t, 0 ≤ w t)
    (hsum_base : Summable (fun t : {t : Fin m → ℕ // Antitone t} ↦
      (1 / ((t.1 ⟨0, hm⟩ + c : ℕ) : ℝ)) * w t)) :
    Summable (antitoneStep c w) ∧ (∑' n, antitoneStep c w n) =
      ∑' t : {t : Fin m → ℕ // Antitone t}, (1 / ((t.1 ⟨0, hm⟩ + c : ℕ) : ℝ)) * w t := by
  let G : ({t : Fin m → ℕ // Antitone t} × ℕ) → ℝ :=
    fun p ↦ antitoneStep c w ((antitoneConsEquiv hm).symm p)
  have hG_hasSum : ∀ t : {t : Fin m → ℕ // Antitone t},
      HasSum (fun k : ℕ ↦ G (t, k)) ((1 / ((t.1 ⟨0, hm⟩ + c : ℕ) : ℝ)) * w t) := fun t ↦ by
    refine ((hasSum_one_div_add_mul_add_one (Nat.cast_pos.mpr (by omega))).mul_right
      (w t)).congr_fun fun k ↦ ?_
    let n₀ := (antitoneConsEquiv hm).symm (t, k)
    have htail : (⟨fun i ↦ n₀.1 i.succ,
        fun _ _ hij ↦ n₀.2 (Fin.succ_le_succ_iff.mpr hij)⟩ : {t : Fin m → ℕ // Antitone t}) = t :=
      Subtype.ext (funext fun _ ↦ rfl)
    dsimp only [G, antitoneStep]
    rw [htail, show n₀.1 0 = k + t.1 ⟨0, hm⟩ from rfl]; congr 1; congr 1; push_cast; ring
  have hG_row : ∀ t, Summable (fun k : ℕ ↦ G (t, k)) := fun t ↦ (hG_hasSum t).summable
  have hG_tsum : (fun t ↦ ∑' k : ℕ, G (t, k)) =
      fun t ↦ (1 / ((t.1 ⟨0, hm⟩ + c : ℕ) : ℝ)) * w t := funext fun t ↦ (hG_hasSum t).tsum_eq
  have hG_sum : Summable G :=
    (summable_prod_of_nonneg fun _ ↦ mul_nonneg (by positivity) (hw_nonneg _)).mpr
      ⟨hG_row, hsum_base.congr (congrFun hG_tsum.symm)⟩
  refine ⟨(antitoneConsEquiv hm).symm.summable_iff.mp hG_sum, ?_⟩
  rw [← (antitoneConsEquiv hm).symm.tsum_eq]
  change (∑' p : {t : Fin m → ℕ // Antitone t} × ℕ, G p) = _
  rw [hG_sum.tsum_prod' hG_row, hG_tsum]

private lemma unsignedZetaStarFrom_two_eq_ofFn {r : ℕ} {s : List ℕ} (hlen : s.length = r) :
    MultipleZeta.unsignedZetaStarFrom 2 s = ∑' n : {n : Fin r → ℕ // Antitone n},
      ∏ i : Fin r, 1 / (((n.1 i + 2 : ℕ) : ℝ) ^ (s[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm))) := by
  subst hlen; rfl

private lemma summable_unsignedZetaStarFrom_two_length {r : ℕ} {s : List ℕ}
    (hs : IsAdmissibleIndex s) (hlen : s.length = r) :
    Summable (fun n : {n : Fin r → ℕ // Antitone n} ↦
      ∏ i : Fin r,
        1 / (((n.1 i + 2 : ℕ) : ℝ) ^ (s[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm)))) := by
  subst hlen
  exact MultipleZeta.summable_unsignedZetaStarFrom (m := 2) (by decide)
    (fun c hc ↦ hs.one_le_mem hc) (fun hne ↦ hs.two_le_head hne)

private lemma prod_append_singleton_one {r : ℕ} {u v : List ℕ} (hv : v = u ++ [1])
    (hlen : u.length = r) (hlen1 : v.length = r + 1) (m : Fin (r + 1) → ℕ) :
    (∏ j : Fin (r + 1),
      1 / (((m j + 2 : ℕ) : ℝ) ^ (v[j.1]'(Nat.lt_of_lt_of_eq j.2 hlen1.symm)))) =
    (∏ i : Fin r,
      1 / (((m ⟨i.1, by omega⟩ + 2 : ℕ) : ℝ) ^ (u[i.1]'(Nat.lt_of_lt_of_eq i.2 hlen.symm)))) *
      (1 / ((m ⟨r, by omega⟩ + 2 : ℕ) : ℝ)) := by
  subst hlen; subst hv; rw [Fin.prod_univ_castSucc]; congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hidx : (u ++ ([1] : List ℕ))[i.castSucc.1]'(Nat.lt_of_lt_of_eq i.castSucc.2 hlen1.symm) =
        u[i.1] := List.getElem_append_left i.2
    rw [hidx, show i.castSucc = (⟨i.1, by omega⟩ : Fin (u.length + 1)) from
      Fin.ext (Fin.val_castSucc i)]
  · have hidx : (u ++ ([1] : List ℕ))[(Fin.last u.length).1]'(Nat.lt_of_lt_of_eq
        (Fin.last u.length).2 hlen1.symm) = 1 := by
      dsimp only [Fin.val_last]; rw [List.getElem_append_right le_rfl]; simp
    rw [hidx, pow_one, show Fin.last u.length = (⟨u.length, by omega⟩ : Fin (u.length + 1)) from
      Fin.ext (Fin.val_last u.length)]

private lemma summable_and_tsum_msvLHS {s : List ℕ} (hs : IsAdmissibleIndex s) :
    Summable (fun n : {n : Fin (s.length + 2) → ℕ // Antitone n} ↦
        msvLHS s (fun j ↦ n.1 j + 2)) ∧
      MultipleZeta.unsignedZetaStarFrom 2 (s ++ [1, 1]) =
        ∑' n : {n : Fin (s.length + 2) → ℕ // Antitone n}, msvLHS s (fun j ↦ n.1 j + 2) := by
  let s₁ : List ℕ := s ++ [1]; let s₂ : List ℕ := s₁ ++ [1]
  have hlen1 : s₁.length = s.length + 1 := by simp [s₁]
  have hlen2 : s₂.length = s.length + 1 + 1 := by simp [s₁, s₂]
  have hsum := summable_unsignedZetaStarFrom_two_length
    ((hs.append_singleton le_rfl).append_singleton le_rfl) hlen2
  have hterm : ∀ n : {n : Fin (s.length + 2) → ℕ // Antitone n},
      (∏ j : Fin (s.length + 2),
        1 / (((n.1 j + 2 : ℕ) : ℝ) ^ (s₂[j.1]'(Nat.lt_of_lt_of_eq j.2 hlen2.symm)))) =
        msvLHS s (fun j ↦ n.1 j + 2) := fun n ↦ by
    rw [prod_append_singleton_one rfl hlen1 hlen2 n.1,
      prod_append_singleton_one rfl rfl hlen1 (fun i ↦ n.1 ⟨i.1, by omega⟩)]
    simp only [msvLHS, Fin.getElem_fin]
  exact ⟨hsum.congr hterm, by
    rw [show s ++ [1, 1] = s₂ by simp [s₁, s₂], unsignedZetaStarFrom_two_eq_ofFn hlen2,
      tsum_congr hterm]⟩

private lemma summable_and_tsum_msvRHS₁ {s : List ℕ} (hs : IsAdmissibleIndex s) :
    Summable (fun n : {n : Fin (s.length + 2) → ℕ // Antitone n} ↦
        msvRHS₁ s (fun j ↦ n.1 j + 2)) ∧
      MultipleZeta.unsignedZetaStarFrom 2 (s ++ [1]) =
        ∑' n : {n : Fin (s.length + 2) → ℕ // Antitone n}, msvRHS₁ s (fun j ↦ n.1 j + 2) := by
  let s₁ : List ℕ := s ++ [1]
  have hlen1 : s₁.length = s.length + 1 := by simp [s₁]
  let w₁ : {t : Fin (s.length + 1) → ℕ // Antitone t} → ℝ := fun t ↦
    msvDecProd s (fun i ↦ ((t.1 ⟨i.1, by omega⟩ + 2 : ℕ) : ℝ)) *
      (1 / ((t.1 ⟨s.length, by omega⟩ + 2 : ℕ) : ℝ))
  have hw₁_eq : ∀ t : {t : Fin (s.length + 1) → ℕ // Antitone t},
      (∏ j : Fin (s.length + 1),
        1 / (((t.1 j + 2 : ℕ) : ℝ) ^ (s₁[j.1]'(Nat.lt_of_lt_of_eq j.2 hlen1.symm)))) =
        (1 / ((t.1 ⟨0, by omega⟩ + 2 : ℕ) : ℝ)) * w₁ t := fun t ↦ by
    rw [prod_append_singleton_one rfl rfl hlen1 t.1]; dsimp only [w₁]; rw [← mul_assoc]
    exact congrArg₂ (· * ·) (inv_head_mul_prod_decrementHead hs
      (fun i ↦ ((t.1 ⟨i.1, by omega⟩ + 2 : ℕ) : ℝ))).symm rfl
  have hcons₁ := summable_and_tsum_antitoneCons (m := s.length + 1) (c := 2) (by omega)
    (by decide) w₁
    (fun _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity))
    ((summable_unsignedZetaStarFrom_two_length (hs.append_singleton le_rfl) hlen1).congr hw₁_eq)
  have hterm : ∀ n, antitoneStep 2 w₁ n = msvRHS₁ s (fun j ↦ n.1 j + 2) := fun _ ↦ by
    dsimp only [antitoneStep, w₁, msvRHS₁, msvDecProd]; rw [← mul_assoc]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun i _ ↦ ?_)) ?_
    · rw [show (⟨i.1, by omega⟩ : Fin (s.length + 1)).succ = ⟨i.1 + 1, by omega⟩ from
        Fin.ext (Fin.val_succ _)]
    · rw [show (⟨s.length, by omega⟩ : Fin (s.length + 1)).succ = ⟨s.length + 1, by omega⟩ from
        Fin.ext (Fin.val_succ _)]
  exact ⟨hcons₁.1.congr hterm, by
    change MultipleZeta.unsignedZetaStarFrom 2 s₁ = _
    rw [unsignedZetaStarFrom_two_eq_ofFn hlen1, tsum_congr hw₁_eq, ← hcons₁.2, tsum_congr hterm]⟩

private lemma summable_and_tsum_msvRHS₂ {s : List ℕ} (hs : IsAdmissibleIndex s) :
    Summable (fun n : {n : Fin (s.length + 2) → ℕ // Antitone n} ↦
        msvRHS₂ s (fun j ↦ n.1 j + 2)) ∧
      MultipleZeta.unsignedZetaStarFrom 2 s =
        ∑' n : {n : Fin (s.length + 2) → ℕ // Antitone n}, msvRHS₂ s (fun j ↦ n.1 j + 2) := by
  have hr : 1 ≤ s.length := hs.one_le_length
  have hsum0 := summable_unsignedZetaStarFrom_two_length hs rfl
  let w₂ : {u : Fin s.length → ℕ // Antitone u} → ℝ :=
    fun u ↦ msvDecProd s (fun i ↦ ((u.1 i + 2 : ℕ) : ℝ))
  have hw₂_mul : ∀ u, (1 / ((u.1 ⟨0, hr⟩ + 2 : ℕ) : ℝ)) * w₂ u =
      ∏ i : Fin s.length, 1 / (((u.1 i + 2 : ℕ) : ℝ) ^ s[i]) := fun u ↦
    inv_head_mul_prod_decrementHead hs (fun i ↦ ((u.1 i + 2 : ℕ) : ℝ))
  have hcons₂a := summable_and_tsum_antitoneCons (m := s.length) (c := 2) hr (by decide) w₂
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity) (hsum0.congr fun u ↦ (hw₂_mul u).symm)
  let w₃ : {t : Fin (s.length + 1) → ℕ // Antitone t} → ℝ := fun t ↦
    (1 / ((t.1 0 + 2 : ℕ) : ℝ)) * msvDecProd s (fun i ↦ ((t.1 i.succ + 2 : ℕ) : ℝ))
  have hw₃_mul : ∀ t, (1 / ((t.1 ⟨0, by omega⟩ + 3 : ℕ) : ℝ)) * w₃ t = antitoneStep 2 w₂ t :=
    fun _ ↦ by
      dsimp only [antitoneStep, w₃, w₂]
      rw [show (⟨0, by omega⟩ : Fin (s.length + 1)) = 0 from rfl, ← mul_assoc,
        one_div_mul_one_div]
      exact congrArg₂ (· * ·) (congrArg (1 / ·) (by push_cast; ring)) rfl
  have hcons₂b := summable_and_tsum_antitoneCons (m := s.length + 1) (c := 3) (by omega)
    (by decide) w₃
    (fun _ ↦ mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity))
    (hcons₂a.1.congr fun t ↦ (hw₃_mul t).symm)
  have hterm : ∀ n, antitoneStep 3 w₃ n = msvRHS₂ s (fun j ↦ n.1 j + 2) := fun _ ↦ by
    have h1_eq : Fin.succ (0 : Fin (s.length + 1)) = (1 : Fin (s.length + 2)) :=
      (Fin.ext (Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.zero_lt_succ s.length)))).symm
    dsimp only [antitoneStep, w₃, msvRHS₂, msvDecProd]
    rw [← mul_assoc, one_div_mul_one_div, h1_eq]
    refine congrArg₂ (· * ·) (congrArg (1 / ·) (by push_cast; ring))
      (Finset.prod_congr rfl fun i _ ↦ ?_)
    rw [show i.succ.succ = (⟨i.1 + 2, by omega⟩ : Fin (s.length + 2)) from
      Fin.ext (by simp [Fin.val_succ])]
  exact ⟨hcons₂b.1.congr hterm, by
    rw [MultipleZeta.unsignedZetaStarFrom_def, ← tsum_congr hw₂_mul, ← hcons₂a.2,
      ← tsum_congr hw₃_mul, ← hcons₂b.2, tsum_congr hterm]⟩

/-- Lemma `\label{mzv}`: for every admissible index tuple $s = (k_1, \dots, k_r) \in \mathcal{S}$,
$\sum_{n_1 \ge \cdots \ge n_{r+2} \ge 2} \frac{1}{n_1^{k_1} \cdots n_r^{k_r} n_{r+1} n_{r+2}} <
\sum_{n_1 \ge \cdots \ge n_{r+1} \ge 2} \frac{1}{n_1^{k_1} \cdots n_r^{k_r} n_{r+1}} +
\sum_{n_1 \ge \cdots \ge n_r \ge 2} \frac{1}{n_1^{k_1} \cdots n_r^{k_r}}$. -/
theorem unsignedZetaStarFrom_append_one_one_lt {s : List ℕ} (hs : IsAdmissibleIndex s) :
    MultipleZeta.unsignedZetaStarFrom 2 (s ++ [1, 1]) <
      MultipleZeta.unsignedZetaStarFrom 2 (s ++ [1]) +
        MultipleZeta.unsignedZetaStarFrom 2 s := by
  have ⟨hsumL, htsumL⟩ := summable_and_tsum_msvLHS hs
  have ⟨hsumR₁, htsumR₁⟩ := summable_and_tsum_msvRHS₁ hs
  have ⟨hsumR₂, htsumR₂⟩ := summable_and_tsum_msvRHS₂ hs
  rw [htsumL, htsumR₁, htsumR₂, ← hsumR₁.tsum_add hsumR₂]
  have hle : (fun n : {n : Fin (s.length + 2) → ℕ // Antitone n} ↦ msvLHS s (fun j ↦ n.1 j + 2)) ≤
      fun n ↦ msvRHS₁ s (fun j ↦ n.1 j + 2) + msvRHS₂ s (fun j ↦ n.1 j + 2) := fun n ↦ by
    by_cases hn0 : n.1 0 + 2 = 2
    · exact (msv_term_eq_of_head_eq_two (n := fun j ↦ n.1 j + 2) hs
        (fun _ _ hij ↦ Nat.add_le_add_right (n.2 hij) 2) (fun _ ↦ by omega) hn0).le
    · exact (msv_term_lt_of_two_lt_head (n := fun j ↦ n.1 j + 2) hs
        (fun _ _ hij ↦ Nat.add_le_add_right (n.2 hij) 2) (fun _ ↦ by omega) (by omega)).le
  let n₁ : {n : Fin (s.length + 2) → ℕ // Antitone n} := ⟨fun _ ↦ 1, antitone_const⟩
  have hlt : msvLHS s (fun j ↦ n₁.1 j + 2) <
      msvRHS₁ s (fun j ↦ n₁.1 j + 2) + msvRHS₂ s (fun j ↦ n₁.1 j + 2) :=
    msv_term_lt_of_two_lt_head (n := fun j ↦ n₁.1 j + 2) hs
      (fun _ _ hij ↦ Nat.add_le_add_right (n₁.2 hij) 2)
      (fun _ ↦ by dsimp [n₁]; omega) (by dsimp [n₁]; omega)
  exact hsumL.tsum_lt_tsum hle hlt (hsumR₁.add hsumR₂)

end MzvSeriesComparison

end Papers.arxiv_2503_23286
