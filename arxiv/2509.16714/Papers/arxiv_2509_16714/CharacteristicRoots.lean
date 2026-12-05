module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuli Chen, Maarten V. de Hoop, Youjun
   Deng, Ching-Lung Lin, Gen Nakamura, "Clustered Eigenvalue Problem for Glassy State Relaxation
   and Its Inverse Problem", arXiv:2509.16714, https://arxiv.org/abs/2509.16714v1, DOI:
   https://doi.org/10.1137/25m1767315. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Interlacing.Basic
public import Papers.arxiv_2509_16714.Basic

import PaperLib.Analysis.Interlacing.Obreschkoff
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial
/-!
# Characteristic and Limit Polynomial Roots for the Extended Burgers Model

Complete real and complex root structure of the $k \to \infty$ limit polynomial $P_N$ and mode-$k$
characteristic polynomial $P_N^k$ for the viscoacoustic Extended Burgers Model on $(0, \pi / 2)$
(`arXiv:2509.16714v1`, `Loreti_problem_submitted_version.tex`).

## Main declarations

* `ebmRootStrip`, `ebmClosedRootStrip`: open and closed vertical strips
  $\{z \in \mathbb{C} \mid (-r_N - a_1)/2 < \mathrm{Re}\,z < (-r_1 - a_1)/2\}$ and its closure.
* `ebmLimitSecularFun`, `ebmCharSecularFun`: rational secular functions
  $f_P(x) = D - \sum_i b_i/(x + r_i)$ and $f_P^k(x) = D + (2k-1)^{-2} x^2 - \sum_i b_i/(x + r_i)$,
  with pole-free polynomial factorization and rate-node sign alternation.
* `ebmLimitRoot`: descending simple real roots $a_1 > \dots > a_N$ of $P_N$, Brändén
  interlacing with `pronyLinearProd`, secular equation, Vieta sum, modulus formula,
  and sign trichotomy relative to `pronyZeroModulus`.
* `ebmCharRealRoot`, `ebmCharRealPart`, `ebmCharResidualQuad`,
  `ebmCharQuadConst`, `exists_ebmCharPoly_complex_roots`: mode-$k$
  interlacing real roots, monic residual quadratic quotient, degree-$N$ Vieta identity, strip
  bounds on $p^k$, and the $(N + 2)$-root complex decomposition of $P_N^k$.
* `ebm_errata_lem4_2_N_eq_one_strip_empty`,
  `ebm_errata_lem4_2_double_top_root`,
  `ebm_errata_lem4_2_three_roots_above_neg_r0`: counterexamples certifying repairs.

## Source correspondence

* Secular functions (`\eqref{n4.1}`--`\eqref{n4.4}`, `\eqref{n4.8}`--`\eqref{n4.10}`):
  `ebmLimitSecularFun`, `ebmLimitSecularFun_strictMonoOn`,
  `eval_pronyLinearProd_mul_ebmLimitSecularFun`, `ebmCharSecularFun`,
  `eval_pronyLinearProd_mul_ebmCharSecularFun`,
  `sign_mul_eval_ebmLimitPoly_neg_rate_pos`,
  `eval_ebmLimitPoly_neg_rate_eq_sign_mul_abs`,
  `sign_mul_eval_ebmCharPoly_neg_rate_pos`,
  `eval_ebmCharPoly_neg_rate_eq_sign_mul_abs`.
* Limit roots (`\label{lem4.1}`, `\eqref{expression_D1}`, `\eqref{rep_D}`, `\eqref{n4.5}`,
  `\eqref{n4.6}`): `ebmLimitRoot`, `isPosLeadRealRooted_ebmLimitPoly`,
  `brandenInterlaces_pronyLinearProd_ebmLimitPoly`,
  `ebmLimitPoly_eq_C_mul_prod`, `ebmLimitRoot_strictAnti`,
  `neg_rate_lt_ebmLimitRoot`, `ebmLimitRoot_lt_neg_rate`,
  `sum_div_ebmLimitRoot_add_eq`, `mul_sum_ebmLimitRoot`,
  `eq_sum_div_sum_ebmLimitRoot_add`, `ebmLimitRoot_zero_lt_zero_iff`,
  `ebmLimitRoot_zero_eq_zero_iff`, `ebmLimitRoot_zero_pos_iff`.
* Mode-$k$ roots, quadratic, Vieta, strips (`\label{lem4.2}`, `\eqref{n4.7}`,
  `\eqref{expression_D2}`, `\eqref{coeff_roots_k}`, `\eqref{n5.18}`, `\eqref{n5.19}`):
  `ebmRootStrip`, `ebmClosedRootStrip`, `ebmCharRealRoot`,
  `eval_ebmCharPoly_ebmCharRealRoot`, `ebmCharRealRoot_strictAnti`,
  `sum_div_ebmCharRealRoot_add_eq`, `le_ebmCharRealRoot_zero_of_eval_eq_zero`,
  `mem_Ioc_of_eval_ebmCharPoly_eq_zero`, `ebmCharRealPart`,
  `ebmCharResidualQuad`, `ebmCharQuadConst`,
  `C_mul_ebmCharPoly_eq_prod_mul_ebmCharResidualQuad`,
  `ebmCharResidualQuad_eq`, `ebmCharQuadConst_add_vieta_eq`,
  `ebmCharRealPart_mem_Icc`, `ebmCharRealPart_mem_Ioo`,
  `exists_ebmCharPoly_complex_roots`.

## Formalization Notes

* In `\label{lem4.2}` (lines 385--399, 428--482 of `Loreti_problem_submitted_version.tex`): (1) for
  $N = 1$, $B_-^D = \emptyset$ while non-real roots have $\mathrm{Re}\,z = (-r_1 - a_1^k)/2 \in
  \overline{B_-^D}$ (`ebm_errata_lem4_2_N_eq_one_strip_empty`), with strict strip for
  $N \ge 2$; (2) $f_P^k$ can have 3 roots in $(-r_1, \infty)$
  (`ebm_errata_lem4_2_three_roots_above_neg_r0`) or a double root at maximal $a_1^k$
  (`ebm_errata_lem4_2_double_top_root`); (3) `\eqref{n5.19}` writes $\Pi_{1 \le j < l
  \le N}$ for the sum $\sum_{1 \le j < l \le N}$. -/

public section

namespace Papers.arxiv_2509_16714
section
open Complex
/-! ### Open and closed vertical strips for non-real characteristic roots -/

/-- Open strip $\{z \in \mathbb{C} \mid (-r_N - a_1)/2 < \mathrm{Re}\,z < (-r_1 - a_1)/2\}$. -/
def ebmRootStrip {N : ℕ} (hN : 1 ≤ N) (r : Fin N → ℝ) (a₁ : ℝ) : Set ℂ :=
  {z : ℂ | (-r ⟨N - 1, by omega⟩ - a₁) / 2 < z.re ∧ z.re < (-r ⟨0, hN⟩ - a₁) / 2}
theorem ebmRootStrip_def {N : ℕ} (hN : 1 ≤ N) (r : Fin N → ℝ) (a₁ : ℝ) : ebmRootStrip hN r a₁ =
    {z : ℂ | (-r ⟨N - 1, by omega⟩ - a₁) / 2 < z.re ∧ z.re < (-r ⟨0, hN⟩ - a₁) / 2} := by rfl
@[simp, grind =] theorem mem_ebmRootStrip_iff {N : ℕ} (hN : 1 ≤ N) (r : Fin N → ℝ) (a₁ : ℝ)
    (z : ℂ) : z ∈ ebmRootStrip hN r a₁ ↔
      (-r ⟨N - 1, by omega⟩ - a₁) / 2 < z.re ∧ z.re < (-r ⟨0, hN⟩ - a₁) / 2 := Iff.rfl
/-- Closed strip $\{z \in \mathbb{C} \mid (-r_N - a_1)/2 \le z.\mathrm{re} \le (-r_1 - a_1)/2\}$. -/
def ebmClosedRootStrip {N : ℕ} (hN : 1 ≤ N) (r : Fin N → ℝ) (a₁ : ℝ) : Set ℂ :=
  {z : ℂ | (-r ⟨N - 1, by omega⟩ - a₁) / 2 ≤ z.re ∧ z.re ≤ (-r ⟨0, hN⟩ - a₁) / 2}
theorem ebmClosedRootStrip_def {N : ℕ} (hN : 1 ≤ N) (r : Fin N → ℝ) (a₁ : ℝ) :
    ebmClosedRootStrip hN r a₁ =
      {z : ℂ | (-r ⟨N - 1, by omega⟩ - a₁) / 2 ≤ z.re ∧ z.re ≤ (-r ⟨0, hN⟩ - a₁) / 2} := by rfl
@[simp, grind =] theorem mem_ebmClosedRootStrip_iff {N : ℕ} (hN : 1 ≤ N) (r : Fin N → ℝ) (a₁ : ℝ)
    (z : ℂ) : z ∈ ebmClosedRootStrip hN r a₁ ↔
      (-r ⟨N - 1, by omega⟩ - a₁) / 2 ≤ z.re ∧ z.re ≤ (-r ⟨0, hN⟩ - a₁) / 2 := Iff.rfl
/-- The open root strip `ebmRootStrip` is contained in `ebmClosedRootStrip`. -/
theorem ebmRootStrip_subset_ebmClosedRootStrip {N : ℕ} (hN : 1 ≤ N) (r : Fin N → ℝ) (a₁ : ℝ) :
    ebmRootStrip hN r a₁ ⊆ ebmClosedRootStrip hN r a₁ := fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩
/-- For $N = 1$, `ebmRootStrip` is always empty because both real-part endpoints coincide. -/
@[simp, grind =] theorem ebmRootStrip_eq_empty_of_one (r : Fin 1 → ℝ) (a₁ : ℝ) :
    ebmRootStrip (le_refl 1) r a₁ = ∅ := by
  ext z; simp only [mem_ebmRootStrip_iff, Set.mem_empty_iff_false, iff_false]
  exact fun ⟨h1, h2⟩ ↦ by linarith
/-- Positive witness: $-1 + i$ belongs to `ebmRootStrip` for $r = (1, 3)$ and $a_1 = 0$. -/
theorem neg_one_add_I_mem_ebmRootStrip :
    (-1 : ℂ) + Complex.I ∈ ebmRootStrip (by decide) ![1, 3] 0 := by
  simp [mem_ebmRootStrip_iff]; norm_num
/-- Positive witness: $-1 + i$ belongs to `ebmClosedRootStrip` for $r = (1, 3)$ and $a_1 = 0$. -/
theorem neg_one_add_I_mem_ebmClosedRootStrip :
    (-1 : ℂ) + Complex.I ∈ ebmClosedRootStrip (by decide) ![1, 3] 0 :=
  ebmRootStrip_subset_ebmClosedRootStrip _ _ _ neg_one_add_I_mem_ebmRootStrip
/-- Negative witness: $0$ does not belong to `ebmClosedRootStrip` for $r = (1, 3)$ and $a_1 = 0$. -/
theorem zero_notMem_ebmClosedRootStrip : (0 : ℂ) ∉ ebmClosedRootStrip (by decide) ![1, 3] 0 := by
  simp [mem_ebmClosedRootStrip_iff]; norm_num
/-- Negative witness: $0$ does not belong to `ebmRootStrip` for $r = (1, 3)$ and $a_1 = 0$. -/
theorem zero_notMem_ebmRootStrip : (0 : ℂ) ∉ ebmRootStrip (by decide) ![1, 3] 0 :=
  fun h ↦ zero_notMem_ebmClosedRootStrip (ebmRootStrip_subset_ebmClosedRootStrip _ _ _ h)

end
section
open Polynomial
/-! ### Secular rational functions and rate-node sign alternation -/

/-- Secular rational function $f_P(x) = D - \sum_{i=1}^N b_i / (x + r_i)$ for `ebmLimitPoly`. -/
noncomputable def ebmLimitSecularFun (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (x : ℝ) : ℝ :=
  D - ∑ i, b i / (x + r i)
theorem ebmLimitSecularFun_def (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (x : ℝ) :
    ebmLimitSecularFun D r b x = D - ∑ i, b i / (x + r i) := by rfl
@[simp, grind =] theorem ebmLimitSecularFun_zero (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) :
    ebmLimitSecularFun D r b 0 = D - pronyZeroModulus r b := by
  simp [ebmLimitSecularFun_def, pronyZeroModulus_def]
/-- Under $N \ge 1$, `StrictMono r`, and $b_i > 0$, `ebmLimitSecularFun D r b` is strictly
increasing on $(-r_1, \infty)$. -/
theorem ebmLimitSecularFun_strictMonoOn (D : ℝ) {N : ℕ} (hN : 1 ≤ N) {r b : Fin N → ℝ}
    (hr : StrictMono r) (hb : ∀ i, 0 < b i) :
    StrictMonoOn (ebmLimitSecularFun D r b) (Set.Ioi (-r ⟨0, hN⟩)) := fun x hx y _ hxy ↦ by
  simp only [Set.mem_Ioi] at hx; rw [ebmLimitSecularFun_def, ebmLimitSecularFun_def]
  refine sub_lt_sub_left (Finset.sum_lt_sum_of_nonempty ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i _ ↦ ?_) D
  have hri : r ⟨0, hN⟩ ≤ r i := hr.monotone (show (⟨0, hN⟩ : Fin N) ≤ i from Nat.zero_le i.val)
  exact div_lt_div_of_pos_left (hb i) (by linarith) (by linarith)
/-- Pole-free factorization `(pronyLinearProd r).eval x * ebmLimitSecularFun D r b x = P_N(x)`. -/
theorem eval_pronyLinearProd_mul_ebmLimitSecularFun (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) {x : ℝ}
    (hx : ∀ i, x + r i ≠ 0) :
    (pronyLinearProd r).eval x * ebmLimitSecularFun D r b x = (ebmLimitPoly D r b).eval x := by
  rw [eval_pronyLinearProd, ebmLimitSecularFun_def, eval_ebmLimitPoly, mul_sub, mul_comm _ D,
    Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ x + r j) (Finset.mem_univ i),
    mul_comm (x + r i), mul_assoc, mul_div_cancel₀ _ (hx i), mul_comm]
/-- Mode-$k$ secular function $f_P^k(x) = D + (2k-1)^{-2} x^2 - \sum_{i=1}^N b_i / (x + r_i)$. -/
noncomputable def ebmCharSecularFun (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  D + ((ebmModeFreq k) ^ 2)⁻¹ * x ^ 2 - ∑ i, b i / (x + r i)
theorem ebmCharSecularFun_def (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) (x : ℝ) :
    ebmCharSecularFun D r b k x =
      D + ((ebmModeFreq k) ^ 2)⁻¹ * x ^ 2 - ∑ i, b i / (x + r i) := by rfl
@[simp, grind =] theorem ebmCharSecularFun_zero (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) :
    ebmCharSecularFun D r b k 0 = D - pronyZeroModulus r b := by
  simp [ebmCharSecularFun_def, pronyZeroModulus_def]
/-- Pole-free identity `(pronyLinearProd r).eval x * ebmCharSecularFun D r b k x = P_N^k(x)`. -/
theorem eval_pronyLinearProd_mul_ebmCharSecularFun (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ)
    {x : ℝ} (hx : ∀ i, x + r i ≠ 0) :
    (pronyLinearProd r).eval x * ebmCharSecularFun D r b k x = (ebmCharPoly D r b k).eval x := by
  have h : ebmCharSecularFun D r b k x =
      ebmLimitSecularFun D r b x + ((ebmModeFreq k) ^ 2)⁻¹ * x ^ 2 := by
    rw [ebmCharSecularFun_def, ebmLimitSecularFun_def]; ring
  rw [h, mul_add, eval_pronyLinearProd_mul_ebmLimitSecularFun D r b hx,
    ebmCharPoly_eq_ebmLimitPoly_add]; simp [mul_assoc, mul_comm]
/-- Under $r_i > 0$, `(ebmCharPoly D r b k).eval 0 = 0` iff `D = pronyZeroModulus r b`. -/
theorem eval_ebmCharPoly_zero_eq_zero_iff (D : ℝ) {N : ℕ} {r : Fin N → ℝ} (hr_pos : ∀ i, 0 < r i)
    (b : Fin N → ℝ) (k : ℕ) : (ebmCharPoly D r b k).eval 0 = 0 ↔ D = pronyZeroModulus r b := by
  have hx : ∀ i, (0 : ℝ) + r i ≠ 0 := fun i ↦ by rw [zero_add]; exact (hr_pos i).ne'
  have hprod : (pronyLinearProd r).eval 0 ≠ 0 := by
    rw [eval_pronyLinearProd]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx i
  rw [← eval_pronyLinearProd_mul_ebmCharSecularFun D r b k hx, mul_eq_zero, or_iff_right hprod,
    ebmCharSecularFun_zero, sub_eq_zero]
private lemma card_erase_filter_lt {N : ℕ} (i : Fin N) :
    ((Finset.univ.erase i).filter fun j : Fin N ↦ j < i).card = (i : ℕ) := by
  have hsub : ((Finset.univ.erase i).filter fun j : Fin N ↦ j < i).image Fin.val =
      Finset.range (i : ℕ) := by
    ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true, Finset.mem_range, Fin.lt_def]
    exact ⟨fun ⟨j, ⟨_, hji⟩, hjm⟩ ↦ hjm ▸ hji, fun hm ↦ ⟨⟨m, hm.trans i.isLt⟩,
      ⟨fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega, hm⟩, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, hsub, Finset.card_range]
/-- Rate-node sign alternation for `ebmLimitPoly`: $(-1)^{i+1} P_N(-r_i) > 0$. -/
theorem sign_mul_eval_ebmLimitPoly_neg_rate_pos (D : ℝ) {N : ℕ} {r b : Fin N → ℝ}
    (hr : StrictMono r) (hb : ∀ i, 0 < b i) (i : Fin N) :
    0 < (-1 : ℝ) ^ ((i : ℕ) + 1) * (ebmLimitPoly D r b).eval (-r i) := by
  rw [eval_ebmLimitPoly_neg_rate]
  have hpow : (-1 : ℝ) ^ (i : ℕ) = ∏ j ∈ Finset.univ.erase i, if j < i then (-1 : ℝ) else 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, card_erase_filter_lt]
  have hrew : (-1 : ℝ) ^ ((i : ℕ) + 1) * (-b i * ∏ j ∈ Finset.univ.erase i, (-r i + r j)) =
      b i * ∏ j ∈ Finset.univ.erase i, ((if j < i then (-1 : ℝ) else 1) * (-r i + r j)) := by
    rw [pow_succ, hpow, Finset.prod_mul_distrib]; ring
  rw [hrew]; refine mul_pos (hb i) (Finset.prod_pos fun j hj ↦ ?_); split_ifs with hlt
  · linarith [hr hlt]
  · linarith [hr (lt_of_le_of_ne (le_of_not_gt hlt) (Finset.mem_erase.mp hj).1.symm)]
/-- Explicit signed-magnitude formula for `ebmLimitPoly D r b` at $-r_i$. -/
theorem eval_ebmLimitPoly_neg_rate_eq_sign_mul_abs (D : ℝ) {N : ℕ} {r b : Fin N → ℝ}
    (hr : StrictMono r) (hb : ∀ i, 0 < b i) (i : Fin N) : (ebmLimitPoly D r b).eval (-r i) =
      (-1 : ℝ) ^ ((i : ℕ) + 1) * |b i * ∏ j ∈ Finset.univ.erase i, (-r i + r j)| := by
  have hpos := sign_mul_eval_ebmLimitPoly_neg_rate_pos D hr hb i
  have hsq : (-1 : ℝ) ^ ((i : ℕ) + 1) * (-1 : ℝ) ^ ((i : ℕ) + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have habs : |(-1 : ℝ) ^ ((i : ℕ) + 1) * (ebmLimitPoly D r b).eval (-r i)| =
      |b i * ∏ j ∈ Finset.univ.erase i, (-r i + r j)| := by rw [abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, eval_ebmLimitPoly_neg_rate, neg_mul, abs_neg]
  rw [← habs, abs_of_pos hpos, ← mul_assoc, hsq, one_mul]
/-- Rate-node sign alternation for `ebmCharPoly`: $(-1)^{i+1} P_N^k(-r_i) > 0$. -/
theorem sign_mul_eval_ebmCharPoly_neg_rate_pos (D : ℝ) {N : ℕ} {r b : Fin N → ℝ} (hr : StrictMono r)
    (hb : ∀ i, 0 < b i) (k : ℕ) (i : Fin N) :
    0 < (-1 : ℝ) ^ ((i : ℕ) + 1) * (ebmCharPoly D r b k).eval (-r i) := by
  rw [eval_ebmCharPoly_neg_rate, ← eval_ebmLimitPoly_neg_rate D]
  exact sign_mul_eval_ebmLimitPoly_neg_rate_pos D hr hb i
/-- Explicit signed-magnitude formula for `ebmCharPoly D r b k` at $-r_i$. -/
theorem eval_ebmCharPoly_neg_rate_eq_sign_mul_abs (D : ℝ) {N : ℕ} {r b : Fin N → ℝ}
    (hr : StrictMono r) (hb : ∀ i, 0 < b i) (k : ℕ) (i : Fin N) :
    (ebmCharPoly D r b k).eval (-r i) =
      (-1 : ℝ) ^ ((i : ℕ) + 1) * |b i * ∏ j ∈ Finset.univ.erase i, (-r i + r j)| := by
  rw [eval_ebmCharPoly_neg_rate, ← eval_ebmLimitPoly_neg_rate D]
  exact eval_ebmLimitPoly_neg_rate_eq_sign_mul_abs D hr hb i
/-! ### Limit polynomial real roots, interlacing, and modulus representation -/
private lemma isPosLeadRealRooted_pronyLinearProd {N : ℕ} (r : Fin N → ℝ) :
    (pronyLinearProd r).IsPosLeadRealRooted :=
  ⟨splits_pronyLinearProd r, by rw [(monic_pronyLinearProd r).leadingCoeff]; exact zero_lt_one⟩
private lemma sortedRootsDesc_pronyLinearProd_of_strictMono {N : ℕ} {r : Fin N → ℝ}
    (hr : StrictMono r) :
    (pronyLinearProd r).sortedRootsDesc = List.ofFn fun j : Fin N ↦ -r j := by
  have huniv : (Finset.univ : Finset (Fin N)).val = (List.finRange N : Multiset (Fin N)) :=
    Multiset.ext.mpr fun j ↦ by rw [Multiset.count_univ, Multiset.coe_count,
      List.count_eq_one_of_mem (List.nodup_finRange N) (List.mem_finRange j)]
  have hperm : (pronyLinearProd r).sortedRootsDesc.Perm (List.ofFn fun j : Fin N ↦ -r j) := by
    rw [← Multiset.coe_eq_coe, coe_sortedRootsDesc, roots_pronyLinearProd, huniv,
      List.ofFn_eq_map, Multiset.map_coe]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1) (pairwise_ge_sortedRootsDesc _)
    (List.pairwise_ofFn.mpr fun _ _ hij ↦ (neg_lt_neg (hr hij)).le)
private lemma nodup_roots_pronyLinearProd {N : ℕ} {r : Fin N → ℝ} (hr : StrictMono r) :
    (pronyLinearProd r).roots.Nodup := by
  rw [← nodup_sortedRootsDesc_iff, sortedRootsDesc_pronyLinearProd_of_strictMono hr,
    List.nodup_ofFn]
  exact fun _ _ hij ↦ hr.injective (neg_inj.mp hij)
private lemma isCoprime_pronyLinearProd_of_eval_neg_ne_zero {N : ℕ} (r : Fin N → ℝ) {f : ℝ[X]}
    (hf : ∀ i, f.eval (-r i) ≠ 0) : IsCoprime (pronyLinearProd r) f := by
  rw [pronyLinearProd_def]; refine IsCoprime.prod_left fun i _ ↦ ?_
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (p := f) (a := -r i); rw [C_neg, sub_neg_eq_add] at hq
  refine ⟨-C (f.eval (-r i))⁻¹ * q, C (f.eval (-r i))⁻¹, ?_⟩
  have hsub : f - (X + C (r i)) * q = C (f.eval (-r i)) := by linear_combination hq
  calc -C (f.eval (-r i))⁻¹ * q * (X + C (r i)) + C (f.eval (-r i))⁻¹ * f =
      C (f.eval (-r i))⁻¹ * (f - (X + C (r i)) * q) := by ring
    _ = 1 := by rw [hsub, ← C_mul, inv_mul_cancel₀ (hf i), C_1]
private lemma add_rate_ne_zero_of_interlace {N : ℕ} {r a : Fin N → ℝ} (hr : StrictMono r)
    (hgt : ∀ j, -r j < a j) (hlt : ∀ ⦃i j : Fin N⦄, i < j → a j < -r i) (j i : Fin N) :
    a j + r i ≠ 0 := (lt_trichotomy i j).elim (fun hij ↦ by linarith [hlt hij]) fun h ↦
  h.elim (fun heq ↦ by subst heq; linarith [hgt i]) fun hji ↦ by linarith [hgt j, hr hji]
/-- The $j$-th descending real root $a_{j+1}$ of `ebmLimitPoly D r b` (defaulting to $0$). -/
noncomputable def ebmLimitRoot (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (j : Fin N) : ℝ :=
  ((ebmLimitPoly D r b).sortedRootsDesc).getD (j : ℕ) 0
theorem ebmLimitRoot_def (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (j : Fin N) :
    ebmLimitRoot D r b j = ((ebmLimitPoly D r b).sortedRootsDesc).getD (j : ℕ) 0 := by rfl
section LimitRoots
variable {D : ℝ} {N : ℕ} {r b : Fin N → ℝ}
private lemma ebmLimitPoly_posLead_and_brandenInterlaces (hD : 0 < D) (hr : StrictMono r)
    (hb : ∀ i, 0 < b i) : (ebmLimitPoly D r b).IsPosLeadRealRooted ∧
      (pronyLinearProd r).BrandenInterlaces (ebmLimitPoly D r b) := by
  refine brandenInterlaces_right_of_eval_sortedRootsDesc_sign
    (isPosLeadRealRooted_pronyLinearProd r) (nodup_roots_pronyLinearProd hr)
    (by rw [leadingCoeff_ebmLimitPoly hD.ne']; exact hD)
    (Or.inl (by rw [natDegree_ebmLimitPoly hD.ne', natDegree_pronyLinearProd])) fun i hi ↦ ?_
  have hi' : i < N := by simpa [sortedRootsDesc_pronyLinearProd_of_strictMono hr] using hi
  have hget : (pronyLinearProd r).sortedRootsDesc[i] = -r ⟨i, hi'⟩ := by
    simp [sortedRootsDesc_pronyLinearProd_of_strictMono hr]
  rw [hget]; exact sign_mul_eval_ebmLimitPoly_neg_rate_pos D hr hb ⟨i, hi'⟩
/-- For $D > 0$, `StrictMono r`, and $b_i > 0$, `ebmLimitPoly D r b` is positive-leading
real-rooted. -/
theorem isPosLeadRealRooted_ebmLimitPoly (hD : 0 < D) (hr : StrictMono r) (hb : ∀ i, 0 < b i) :
    (ebmLimitPoly D r b).IsPosLeadRealRooted :=
  (ebmLimitPoly_posLead_and_brandenInterlaces hD hr hb).1
/-- Under $D > 0$, `StrictMono r`, and $b_i > 0$, `ebmLimitPoly D r b` splits over $\mathbb{R}$. -/
theorem splits_ebmLimitPoly (hD : 0 < D) (hr : StrictMono r) (hb : ∀ i, 0 < b i) :
    (ebmLimitPoly D r b).Splits := (isPosLeadRealRooted_ebmLimitPoly hD hr hb).splits
/-- For $D > 0$, `StrictMono r`, and $b_i > 0$, `pronyLinearProd r ≪ ebmLimitPoly D r b`. -/
theorem brandenInterlaces_pronyLinearProd_ebmLimitPoly (hD : 0 < D) (hr : StrictMono r)
    (hb : ∀ i, 0 < b i) : (pronyLinearProd r).BrandenInterlaces (ebmLimitPoly D r b) :=
  (ebmLimitPoly_posLead_and_brandenInterlaces hD hr hb).2
/-- Under $D > 0$, `StrictMono r`, and $b_i > 0$, `pronyLinearProd r` interlaces `ebmLimitPoly`. -/
theorem hasInterlacingRoots_pronyLinearProd_ebmLimitPoly (hD : 0 < D) (hr : StrictMono r)
    (hb : ∀ i, 0 < b i) : (pronyLinearProd r).HasInterlacingRoots (ebmLimitPoly D r b) :=
  (brandenInterlaces_pronyLinearProd_ebmLimitPoly hD hr hb).hasInterlacingRoots
    (monic_pronyLinearProd r).ne_zero (ebmLimitPoly_ne_zero hD.ne' r b)
private lemma isCoprime_pronyLinearProd_ebmLimitPoly (D : ℝ) (hr : StrictMono r)
    (hb : ∀ i, 0 < b i) : IsCoprime (pronyLinearProd r) (ebmLimitPoly D r b) :=
  isCoprime_pronyLinearProd_of_eval_neg_ne_zero r fun i ↦
    right_ne_zero_of_mul (sign_mul_eval_ebmLimitPoly_neg_rate_pos D hr hb i).ne'
/-- Under $D > 0$, `StrictMono r`, and $b_i > 0$, all roots of `ebmLimitPoly D r b` are simple. -/
theorem nodup_roots_ebmLimitPoly (hD : 0 < D) (hr : StrictMono r) (hb : ∀ i, 0 < b i) :
    (ebmLimitPoly D r b).roots.Nodup :=
  (hasInterlacingRoots_pronyLinearProd_ebmLimitPoly hD hr hb).nodup_right_of_isCoprime
    (monic_pronyLinearProd r).ne_zero (ebmLimitPoly_ne_zero hD.ne' r b)
    (isCoprime_pronyLinearProd_ebmLimitPoly D hr hb)
/-- Under $D > 0$, `StrictMono r`, and $b_i > 0$, `ebmLimitPoly D r b` has $N$ real roots. -/
theorem card_roots_ebmLimitPoly (hD : 0 < D) (hr : StrictMono r) (hb : ∀ i, 0 < b i) :
    (ebmLimitPoly D r b).roots.card = N := by
  rw [(isPosLeadRealRooted_ebmLimitPoly hD hr hb).card_roots_eq_natDegree,
    natDegree_ebmLimitPoly hD.ne']
/-- `(ebmLimitPoly D r b).sortedRootsDesc` has length $N$ when $D > 0$, `StrictMono r`, and
$b_i > 0$. -/
theorem length_sortedRootsDesc_ebmLimitPoly (hD : 0 < D) (hr : StrictMono r) (hb : ∀ i, 0 < b i) :
    ((ebmLimitPoly D r b).sortedRootsDesc).length = N := by
  rw [length_sortedRootsDesc, card_roots_ebmLimitPoly hD hr hb]
/-- `(ebmLimitPoly D r b).sortedRootsDesc` equals `List.ofFn (ebmLimitRoot D r b)`. -/
theorem sortedRootsDesc_ebmLimitPoly (hD : 0 < D) (hr : StrictMono r) (hb : ∀ i, 0 < b i) :
    (ebmLimitPoly D r b).sortedRootsDesc = List.ofFn (ebmLimitRoot D r b) :=
  List.ext_getElem (by rw [length_sortedRootsDesc_ebmLimitPoly hD hr hb, List.length_ofFn])
    fun i hi₁ _ ↦ by rw [List.getElem_ofFn, ebmLimitRoot_def, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi₁, Option.getD_some]
/-- Each `ebmLimitRoot D r b j` is a real root of `ebmLimitPoly D r b`. -/
theorem eval_ebmLimitPoly_ebmLimitRoot (hD : 0 < D) (hr : StrictMono r) (hb : ∀ i, 0 < b i)
    (j : Fin N) : (ebmLimitPoly D r b).eval (ebmLimitRoot D r b j) = 0 := by
  have hmem : ebmLimitRoot D r b j ∈ (ebmLimitPoly D r b).sortedRootsDesc := by
    rw [sortedRootsDesc_ebmLimitPoly hD hr hb]; exact List.mem_ofFn.mpr ⟨j, rfl⟩
  exact (mem_roots (ebmLimitPoly_ne_zero hD.ne' r b)).mp (mem_sortedRootsDesc.mp hmem)
/-- Characterization of all real roots of `ebmLimitPoly D r b` via `ebmLimitRoot D r b`. -/
theorem eval_ebmLimitPoly_eq_zero_iff (hD : 0 < D) (hr : StrictMono r) (hb : ∀ i, 0 < b i)
    (x : ℝ) : (ebmLimitPoly D r b).eval x = 0 ↔ ∃ j, x = ebmLimitRoot D r b j := by
  rw [← IsRoot.def, ← mem_roots (ebmLimitPoly_ne_zero hD.ne' r b), ← mem_sortedRootsDesc,
    sortedRootsDesc_ebmLimitPoly hD hr hb, List.mem_ofFn]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩⟩
/-- Complete linear factorization $P_N(\lambda) = D \prod_{j=1}^N (\lambda - a_j)$. -/
theorem ebmLimitPoly_eq_C_mul_prod (hD : 0 < D) (hr : StrictMono r) (hb : ∀ i, 0 < b i) :
    ebmLimitPoly D r b = C D * ∏ j : Fin N, (X - C (ebmLimitRoot D r b j)) := by
  conv_lhs => rw [(splits_ebmLimitPoly hD hr hb).eq_prod_roots]
  rw [leadingCoeff_ebmLimitPoly hD.ne', ← coe_sortedRootsDesc,
    sortedRootsDesc_ebmLimitPoly hD hr hb, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn]
  change C D * (List.ofFn fun j : Fin N ↦ X - C (ebmLimitRoot D r b j)).prod = _
  rw [List.prod_ofFn]
/-- The roots `ebmLimitRoot D r b` are strictly decreasing with respect to $j$. -/
theorem ebmLimitRoot_strictAnti (hD : 0 < D) (hr : StrictMono r) (hb : ∀ i, 0 < b i) :
    StrictAnti (ebmLimitRoot D r b) := fun i j hij ↦ by
  have hlen := length_sortedRootsDesc_ebmLimitPoly hD hr hb
  simpa only [sortedRootsDesc_ebmLimitPoly hD hr hb, List.getElem_ofFn] using
    sortedRootsDesc_strictAnti_of_nodup (nodup_roots_ebmLimitPoly hD hr hb)
      (hlen.symm ▸ i.isLt) (hlen.symm ▸ j.isLt) hij
/-- Lower interlacing bound $-r_j < a_j$ for every $j \in \mathrm{Fin}\,N$. -/
theorem neg_rate_lt_ebmLimitRoot (hD : 0 < D) (hr : StrictMono r) (hb : ∀ i, 0 < b i) (j : Fin N) :
    -r j < ebmLimitRoot D r b j := by
  have hint := hasInterlacingRoots_pronyLinearProd_ebmLimitPoly hD hr hb
  have hstrict := (hint.strict_lt_of_isCoprime (monic_pronyLinearProd r).ne_zero
    (ebmLimitPoly_ne_zero hD.ne' r b) (isCoprime_pronyLinearProd_ebmLimitPoly D hr hb)).1 (j : ℕ)
    (by simp [sortedRootsDesc_pronyLinearProd_of_strictMono hr])
    (by rw [length_sortedRootsDesc_ebmLimitPoly hD hr hb]; exact j.isLt)
  simpa only [sortedRootsDesc_pronyLinearProd_of_strictMono hr,
    sortedRootsDesc_ebmLimitPoly hD hr hb, List.getElem_ofFn] using hstrict
/-- Upper interlacing bound $a_j < -r_i$ whenever $i < j$. -/
theorem ebmLimitRoot_lt_neg_rate (hD : 0 < D) (hr : StrictMono r) (hb : ∀ i, 0 < b i)
    ⦃i j : Fin N⦄ (hij : i < j) : ebmLimitRoot D r b j < -r i := by
  have hi1 : (i : ℕ) + 1 < N := lt_of_le_of_lt (Nat.succ_le_of_lt hij) j.isLt
  have hint := hasInterlacingRoots_pronyLinearProd_ebmLimitPoly hD hr hb
  have hstep := (hint.strict_lt_of_isCoprime (monic_pronyLinearProd r).ne_zero
    (ebmLimitPoly_ne_zero hD.ne' r b) (isCoprime_pronyLinearProd_ebmLimitPoly D hr hb)).2 (i : ℕ)
    (by simp [sortedRootsDesc_pronyLinearProd_of_strictMono hr])
    (by rw [length_sortedRootsDesc_ebmLimitPoly hD hr hb]; exact hi1)
  simp only [sortedRootsDesc_pronyLinearProd_of_strictMono hr,
    sortedRootsDesc_ebmLimitPoly hD hr hb, List.getElem_ofFn] at hstep
  exact lt_of_le_of_lt
    ((ebmLimitRoot_strictAnti hD hr hb).antitone (Fin.le_def.mpr (Nat.succ_le_of_lt hij))) hstep
/-- Secular equation $\sum_{i=1}^N b_i / (a_j + r_i) = D$ for each limit root $a_j$. -/
theorem sum_div_ebmLimitRoot_add_eq (hD : 0 < D) (hr : StrictMono r) (hb : ∀ i, 0 < b i)
    (j : Fin N) : ∑ i, b i / (ebmLimitRoot D r b j + r i) = D := by
  have hne := add_rate_ne_zero_of_interlace hr (neg_rate_lt_ebmLimitRoot hD hr hb)
    (ebmLimitRoot_lt_neg_rate hD hr hb) j
  have heq := eval_pronyLinearProd_mul_ebmLimitSecularFun D r b hne
  rw [eval_ebmLimitPoly_ebmLimitRoot hD hr hb j] at heq
  have hsec := (mul_eq_zero.mp heq).resolve_left
    (by rw [eval_pronyLinearProd]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne i)
  rw [ebmLimitSecularFun_def, sub_eq_zero] at hsec; exact hsec.symm
/-- Vieta sum identity $D \sum_{j=1}^N a_j = \sum_{j=1}^N (b_j - D r_j)$ for `ebmLimitRoot`. -/
theorem mul_sum_ebmLimitRoot (hD : 0 < D) (hr : StrictMono r) (hb : ∀ i, 0 < b i) :
    D * ∑ j, ebmLimitRoot D r b j = ∑ j, (b j - D * r j) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hfac : ebmLimitPoly D r b = C D * pronyLinearProd (fun j ↦ -ebmLimitRoot D r b j) := by
      rw [ebmLimitPoly_eq_C_mul_prod hD hr hb, pronyLinearProd_def]
      congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by simp [sub_eq_add_neg]
    have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff (N - 1)) hfac
    rw [coeff_ebmLimitPoly_pred D hN r b, coeff_C_mul,
      coeff_pronyLinearProd_pred hN (fun j ↦ -ebmLimitRoot D r b j), Finset.sum_neg_distrib]
      at hcoeff; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; linarith
private lemma ebmLimitSecularFun_ebmLimitRoot_eq_zero (hD : 0 < D) (hr : StrictMono r)
    (hb : ∀ i, 0 < b i) (j : Fin N) : ebmLimitSecularFun D r b (ebmLimitRoot D r b j) = 0 := by
  rw [ebmLimitSecularFun_def, sum_div_ebmLimitRoot_add_eq hD hr hb j, sub_self]

end LimitRoots
section LimitModulusAndSign
variable {N : ℕ} {D : ℝ} {r b : Fin N → ℝ}

/-- For $N \ge 1$, the shifted root sum $\sum_{j=1}^N (a_j + r_j)$ is strictly positive. -/
theorem sum_ebmLimitRoot_add_pos (hN : 1 ≤ N) (hD : 0 < D) (hr : StrictMono r)
    (hb : ∀ i, 0 < b i) : 0 < ∑ j, (ebmLimitRoot D r b j + r j) :=
  Finset.sum_pos (fun j _ ↦ by linarith [neg_rate_lt_ebmLimitRoot hD hr hb j])
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
/-- Modulus representation $D = (\sum_{j=1}^N b_j) / \sum_{j=1}^N (a_j + r_j)$ for $N \ge 1$. -/
theorem eq_sum_div_sum_ebmLimitRoot_add (hN : 1 ≤ N) (hD : 0 < D) (hr : StrictMono r)
    (hb : ∀ i, 0 < b i) : D = (∑ j, b j) / ∑ j, (ebmLimitRoot D r b j + r j) := by
  rw [eq_div_iff (sum_ebmLimitRoot_add_pos hN hD hr hb).ne', Finset.sum_add_distrib, mul_add]
  have hvieta := mul_sum_ebmLimitRoot hD hr hb
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hvieta; linarith
/-- Under positive rates $r_i > 0$, $a_1 < 0$ iff `pronyZeroModulus r b < D`. -/
theorem ebmLimitRoot_zero_lt_zero_iff (hN : 1 ≤ N) (hD : 0 < D) (hr : StrictMono r)
    (hr_pos : ∀ i, 0 < r i) (hb : ∀ i, 0 < b i) :
    ebmLimitRoot D r b ⟨0, hN⟩ < 0 ↔ pronyZeroModulus r b < D := by
  rw [← (ebmLimitSecularFun_strictMonoOn D hN hr hb).lt_iff_lt
    (neg_rate_lt_ebmLimitRoot hD hr hb ⟨0, hN⟩) (neg_lt_zero.mpr (hr_pos ⟨0, hN⟩)),
    ebmLimitSecularFun_ebmLimitRoot_eq_zero hD hr hb, ebmLimitSecularFun_zero, sub_pos]
/-- Under positive rates $r_i > 0$, $a_1 = 0$ iff `D = pronyZeroModulus r b`. -/
theorem ebmLimitRoot_zero_eq_zero_iff (hN : 1 ≤ N) (hD : 0 < D) (hr : StrictMono r)
    (hr_pos : ∀ i, 0 < r i) (hb : ∀ i, 0 < b i) :
    ebmLimitRoot D r b ⟨0, hN⟩ = 0 ↔ D = pronyZeroModulus r b := by
  rw [← (ebmLimitSecularFun_strictMonoOn D hN hr hb).injOn.eq_iff
    (neg_rate_lt_ebmLimitRoot hD hr hb ⟨0, hN⟩) (neg_lt_zero.mpr (hr_pos ⟨0, hN⟩)),
    ebmLimitSecularFun_ebmLimitRoot_eq_zero hD hr hb, ebmLimitSecularFun_zero, eq_comm, sub_eq_zero]
/-- Under positive rates $r_i > 0$, $0 < a_1$ iff `D < pronyZeroModulus r b`. -/
theorem ebmLimitRoot_zero_pos_iff (hN : 1 ≤ N) (hD : 0 < D) (hr : StrictMono r)
    (hr_pos : ∀ i, 0 < r i) (hb : ∀ i, 0 < b i) :
    0 < ebmLimitRoot D r b ⟨0, hN⟩ ↔ D < pronyZeroModulus r b := by
  rw [← (ebmLimitSecularFun_strictMonoOn D hN hr hb).lt_iff_lt
    (neg_lt_zero.mpr (hr_pos ⟨0, hN⟩)) (neg_rate_lt_ebmLimitRoot hD hr hb ⟨0, hN⟩),
    ebmLimitSecularFun_ebmLimitRoot_eq_zero hD hr hb, ebmLimitSecularFun_zero, sub_neg]
end LimitModulusAndSign
/-! ### Mode-$k$ interlacing real roots, residual quadratic, and Vieta identities -/
/-- Canonical mode-$k$ real roots $a_{j+1}^k$ of `ebmCharPoly D r b k`: the largest real root for
$j = 0$, and the largest real root in $(-r_j, -r_{j-1})$ for $j \ge 1$. -/
noncomputable def ebmCharRealRoot (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) (j : Fin N) : ℝ :=
  if (j : ℕ) = 0 then ((ebmCharPoly D r b k).sortedRootsDesc).headD 0
  else (((ebmCharPoly D r b k).sortedRootsDesc).filter
    fun x ↦ decide (-r j < x ∧ x < -r ⟨(j : ℕ) - 1, by omega⟩)).headD 0
theorem ebmCharRealRoot_def (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) (j : Fin N) :
    ebmCharRealRoot D r b k j = if (j : ℕ) = 0 then ((ebmCharPoly D r b k).sortedRootsDesc).headD 0
      else (((ebmCharPoly D r b k).sortedRootsDesc).filter
        fun x ↦ decide (-r j < x ∧ x < -r ⟨(j : ℕ) - 1, by omega⟩)).headD 0 := by rfl
private lemma headD_mem_of_mem {l : List ℝ} {x : ℝ} (hx : x ∈ l) (d : ℝ) : l.headD d ∈ l := by
  cases l with | nil => cases hx | cons _ _ => simp
private lemma headD_eq_getElem_zero {l : List ℝ} (hl : 0 < l.length) (d : ℝ) :
    l.headD d = l[0] := by cases l with | nil => simp at hl | cons _ _ => rfl
/-- Every real root of `ebmCharPoly D r b k` is at most `ebmCharRealRoot D r b k ⟨0, hN⟩`. -/
theorem le_ebmCharRealRoot_zero_of_eval_eq_zero (D : ℝ) {N : ℕ} (hN : 1 ≤ N) (r b : Fin N → ℝ)
    {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : (ebmCharPoly D r b k).eval x = 0) :
    x ≤ ebmCharRealRoot D r b k ⟨0, hN⟩ := by
  have hmem := mem_sortedRootsDesc.mpr ((mem_roots (ebmCharPoly_ne_zero D r b hk)).mpr hx)
  rcases List.getElem_of_mem hmem with ⟨i, hi, rfl⟩
  have h0 : 0 < (ebmCharPoly D r b k).sortedRootsDesc.length := Nat.zero_lt_of_lt hi
  rw [ebmCharRealRoot_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, headD_eq_getElem_zero h0]
  exact sortedRootsDesc_antitone h0 hi (Nat.zero_le i)
private lemma exists_root_Ioo_of_eval_mul_neg {f : ℝ[X]} {u v : ℝ} (huv : u < v)
    (hneg : f.eval u * f.eval v < 0) : ∃ x, u < x ∧ x < v ∧ f.eval x = 0 := by
  have hcont : ContinuousOn (fun x ↦ f.eval x) (Set.Icc u v) := f.continuous.continuousOn
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hneg.ne) with hu | hu
  · obtain ⟨x, ⟨hx1, hx2⟩, hfx⟩ := intermediate_value_Ioo huv.le hcont
      ⟨hu, pos_of_mul_neg_right hneg hu.le⟩; exact ⟨x, hx1, hx2, hfx⟩
  · obtain ⟨x, ⟨hx1, hx2⟩, hfx⟩ := intermediate_value_Ioo' huv.le hcont
      ⟨neg_of_mul_neg_right hneg hu.le, hu⟩; exact ⟨x, hx1, hx2, hfx⟩

section ModeKRoots
variable (D : ℝ) {N : ℕ} {r b : Fin N → ℝ} {k : ℕ}
private lemma ebmCharRealRoot_spec (hk : 1 ≤ k) (hr : StrictMono r) (hb : ∀ i, 0 < b i)
    (j : Fin N) : (ebmCharPoly D r b k).eval (ebmCharRealRoot D r b k j) = 0 ∧
      -r j < ebmCharRealRoot D r b k j ∧
      ∀ ⦃i : Fin N⦄, i < j → ebmCharRealRoot D r b k j < -r i := by
  set P := ebmCharPoly D r b k; have hne := ebmCharPoly_ne_zero D r b hk; by_cases hj0 : (j : ℕ) = 0
  · have hlead : 0 < P.leadingCoeff := by
      rw [leadingCoeff_ebmCharPoly D r b hk]
      exact inv_pos.mpr (sq_pos_of_pos (ebmModeFreq_pos hk))
    have hdeg : 0 < P.degree := natDegree_pos_iff_degree_pos.mp
      (by rw [natDegree_ebmCharPoly D r b hk]; omega)
    rcases (((P.tendsto_atTop_of_leadingCoeff_nonneg hdeg hlead.le).eventually
        (Filter.eventually_gt_atTop (0 : ℝ))).and
        (Filter.eventually_gt_atTop (-r ⟨0, j.pos⟩))).exists with ⟨U, hU_pos, hU_gt⟩
    have hs := sign_mul_eval_ebmCharPoly_neg_rate_pos D hr hb k ⟨0, j.pos⟩
    have h1 : (-1 : ℝ) ^ (((⟨0, j.pos⟩ : Fin N) : ℕ) + 1) = -1 := by norm_num
    rw [h1] at hs; obtain ⟨x, hx_gt, _, hfx⟩ :=
      exists_root_Ioo_of_eval_mul_neg hU_gt (mul_neg_of_neg_of_pos (by linarith) hU_pos)
    have hev : P.eval (ebmCharRealRoot D r b k j) = 0 := by
      rw [ebmCharRealRoot_def, ite_eq_left_iff.mpr fun h ↦ absurd hj0 h]
      exact (mem_roots hne).mp (mem_sortedRootsDesc.mp
        (headD_mem_of_mem (mem_sortedRootsDesc.mpr ((mem_roots hne).mpr hfx)) 0))
    have hj_eq : j = ⟨0, j.pos⟩ := Fin.ext hj0
    exact ⟨hev, hj_eq ▸ lt_of_lt_of_le hx_gt (le_ebmCharRealRoot_zero_of_eval_eq_zero D j.pos
      r b hk hfx), fun i hij ↦ absurd hij (by simp [Fin.lt_def, hj0])⟩
  · set j' : Fin N := ⟨(j : ℕ) - 1, by omega⟩
    have hlt : -r j < -r j' := neg_lt_neg (hr (show j' < j by simp [j', Fin.lt_def]; omega))
    have hs1 := sign_mul_eval_ebmCharPoly_neg_rate_pos D hr hb k j'
    have hs2 := sign_mul_eval_ebmCharPoly_neg_rate_pos D hr hb k j
    have hpow : (-1 : ℝ) ^ ((j' : ℕ) + 1) * (-1 : ℝ) ^ ((j : ℕ) + 1) = -1 := by
      rw [show (j : ℕ) = (j' : ℕ) + 1 by simp [j']; omega, pow_succ ((-1 : ℝ)) ((j' : ℕ) + 1),
        ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
    have hmul := mul_pos hs2 hs1
    obtain ⟨x, hx1, hx2, hfx⟩ := exists_root_Ioo_of_eval_mul_neg hlt (by nlinarith)
    have hx_filt : x ∈ P.sortedRootsDesc.filter fun y ↦ decide (-r j < y ∧ y < -r j') :=
      List.mem_filter.mpr ⟨mem_sortedRootsDesc.mpr ((mem_roots hne).mpr hfx),
        decide_eq_true ⟨hx1, hx2⟩⟩; have hmem := List.mem_filter.mp (headD_mem_of_mem hx_filt 0)
    have hbds := of_decide_eq_true hmem.2
    rw [ebmCharRealRoot_def, ite_eq_right_iff.mpr fun h ↦ absurd h hj0]
    refine ⟨(mem_roots hne).mp (mem_sortedRootsDesc.mp hmem.1), hbds.1, fun i hij ↦ ?_⟩
    have hri : r i ≤ r j' := hr.monotone (show i ≤ j' by simp [j', Fin.le_def]; omega)
    linarith [hbds.2]
/-- Every `ebmCharRealRoot D r b k j` is a real root of `ebmCharPoly D r b k` for $k \ge 1$. -/
theorem eval_ebmCharPoly_ebmCharRealRoot (hk : 1 ≤ k) (hr : StrictMono r) (hb : ∀ i, 0 < b i)
    (j : Fin N) : (ebmCharPoly D r b k).eval (ebmCharRealRoot D r b k j) = 0 :=
  (ebmCharRealRoot_spec D hk hr hb j).1
/-- Lower interlacing bound $-r_j < a_j^k$ for every $j \in \mathrm{Fin}\,N$. -/
theorem neg_rate_lt_ebmCharRealRoot (hk : 1 ≤ k) (hr : StrictMono r) (hb : ∀ i, 0 < b i)
    (j : Fin N) : -r j < ebmCharRealRoot D r b k j := (ebmCharRealRoot_spec D hk hr hb j).2.1
/-- Upper interlacing bound $a_j^k < -r_i$ whenever $i < j$. -/
theorem ebmCharRealRoot_lt_neg_rate (hk : 1 ≤ k) (hr : StrictMono r) (hb : ∀ i, 0 < b i)
    ⦃i j : Fin N⦄ (hij : i < j) : ebmCharRealRoot D r b k j < -r i :=
  (ebmCharRealRoot_spec D hk hr hb j).2.2 hij
/-- The canonical mode-$k$ real roots `ebmCharRealRoot D r b k` are strictly decreasing. -/
theorem ebmCharRealRoot_strictAnti (hk : 1 ≤ k) (hr : StrictMono r) (hb : ∀ i, 0 < b i) :
    StrictAnti (ebmCharRealRoot D r b k) := fun i _ hij ↦
  (ebmCharRealRoot_lt_neg_rate D hk hr hb hij).trans (neg_rate_lt_ebmCharRealRoot D hk hr hb i)
/-- Mode-$k$ secular equation $\sum_{i=1}^N b_i/(a_j^k + r_i) = D + (a_j^k)^2/(2k - 1)^2$. -/
theorem sum_div_ebmCharRealRoot_add_eq (hk : 1 ≤ k) (hr : StrictMono r) (hb : ∀ i, 0 < b i)
    (j : Fin N) : ∑ i, b i / (ebmCharRealRoot D r b k j + r i) =
      D + (ebmCharRealRoot D r b k j) ^ 2 / (ebmModeFreq k) ^ 2 := by
  have hne := add_rate_ne_zero_of_interlace hr (neg_rate_lt_ebmCharRealRoot D hk hr hb)
    (ebmCharRealRoot_lt_neg_rate D hk hr hb) j
  have heq := eval_pronyLinearProd_mul_ebmCharSecularFun D r b k hne
  rw [eval_ebmCharPoly_ebmCharRealRoot D hk hr hb j] at heq
  have hsec := (mul_eq_zero.mp heq).resolve_left
    (by rw [eval_pronyLinearProd]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne i)
  rw [ebmCharSecularFun_def, sub_eq_zero] at hsec; rw [div_eq_inv_mul]; linarith

end ModeKRoots

/-- For $N \ge 1$ and $D \ge 0$, `ebmCharPoly D r b k` has no real roots in $(-\infty, -r_N]$. -/
theorem eval_ebmCharPoly_ne_zero_of_le_neg_rate {N : ℕ} (hN : 1 ≤ N) {D : ℝ} (hD : 0 ≤ D)
    {r b : Fin N → ℝ} (hr : StrictMono r) (hb : ∀ i, 0 < b i) (k : ℕ) {x : ℝ}
    (hx : x ≤ -r ⟨N - 1, by omega⟩) : (ebmCharPoly D r b k).eval x ≠ 0 := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact right_ne_zero_of_mul
      (sign_mul_eval_ebmCharPoly_neg_rate_pos D hr hb k ⟨N - 1, by omega⟩).ne'
  · have hx_neg : ∀ i : Fin N, x + r i < 0 := fun i ↦ by
      have := hr.monotone (show i ≤ ⟨N - 1, by omega⟩ by simp [Fin.le_def]; omega); linarith
    have hx_ne : ∀ i : Fin N, x + r i ≠ 0 := fun i ↦ (hx_neg i).ne
    have hprod : (pronyLinearProd r).eval x ≠ 0 := by
      rw [eval_pronyLinearProd]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx_ne i
    rw [← eval_pronyLinearProd_mul_ebmCharSecularFun D r b k hx_ne]
    refine mul_ne_zero hprod ?_; rw [ebmCharSecularFun_def]
    have hq : 0 ≤ ((ebmModeFreq k) ^ 2)⁻¹ * x ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg x)
    have hsum := Finset.sum_neg (fun i _ ↦ div_neg_of_pos_of_neg (hb i) (hx_neg i))
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩; linarith
/-- Every real root of `ebmCharPoly D r b k` lies in $(-r_N, a_1^k]$ when $N \ge 1$, $D \ge 0$. -/
theorem mem_Ioc_of_eval_ebmCharPoly_eq_zero {N : ℕ} (hN : 1 ≤ N) {D : ℝ} (hD : 0 ≤ D)
    {r b : Fin N → ℝ} {k : ℕ} (hk : 1 ≤ k) (hr : StrictMono r) (hb : ∀ i, 0 < b i) {x : ℝ}
    (hx : (ebmCharPoly D r b k).eval x = 0) :
    x ∈ Set.Ioc (-r ⟨N - 1, by omega⟩) (ebmCharRealRoot D r b k ⟨0, hN⟩) :=
  ⟨lt_of_not_ge fun hle ↦ eval_ebmCharPoly_ne_zero_of_le_neg_rate hN hD hr hb k hle hx,
    le_ebmCharRealRoot_zero_of_eval_eq_zero D hN r b hk hx⟩
/-- Parameter $p^k = -(\sum_j r_j + \sum_j a_j^k)/2$ for residual mode-$k$ roots. -/
noncomputable def ebmCharRealPart (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) : ℝ :=
  -((∑ j, r j) + ∑ j, ebmCharRealRoot D r b k j) / 2
theorem ebmCharRealPart_def (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) :
    ebmCharRealPart D r b k = -((∑ j, r j) + ∑ j, ebmCharRealRoot D r b k j) / 2 := by rfl
/-- Monic residual quadratic quotient dividing $(2k - 1)^2 P_N^k$ by $\prod_{j=1}^N (X - a_j^k)$. -/
noncomputable def ebmCharResidualQuad (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) : ℝ[X] :=
  (C ((ebmModeFreq k) ^ 2) * ebmCharPoly D r b k) /ₘ
    ∏ j : Fin N, (X - C (ebmCharRealRoot D r b k j))
theorem ebmCharResidualQuad_def (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) :
    ebmCharResidualQuad D r b k = (C ((ebmModeFreq k) ^ 2) * ebmCharPoly D r b k) /ₘ
      ∏ j : Fin N, (X - C (ebmCharRealRoot D r b k j)) := by rfl
/-- Constant term of `ebmCharResidualQuad D r b k`. -/
noncomputable def ebmCharQuadConst (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) : ℝ :=
  (ebmCharResidualQuad D r b k).coeff 0
theorem ebmCharQuadConst_def (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) (k : ℕ) :
    ebmCharQuadConst D r b k = (ebmCharResidualQuad D r b k).coeff 0 := by rfl
/-- The residual quadratic factor `ebmCharResidualQuad D r b k` has degree $2$ for $k \ge 1$. -/
theorem natDegree_ebmCharResidualQuad (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (ebmCharResidualQuad D r b k).natDegree = 2 := by
  have hQ_monic : (∏ j : Fin N, (X - C (ebmCharRealRoot D r b k j))).Monic :=
    monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hQ_deg : (∏ j : Fin N, (X - C (ebmCharRealRoot D r b k j))).natDegree = N := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]; simp
  rw [ebmCharResidualQuad_def, natDegree_divByMonic _ hQ_monic,
    natDegree_C_mul (pow_ne_zero 2 (ebmModeFreq_ne_zero hk)),
    natDegree_ebmCharPoly D r b hk, hQ_deg, Nat.add_sub_cancel_left]
private lemma eq_X_sq_add_C_mul_X_add_C_of_monic_deg_two {R : ℝ[X]} (hmon : R.Monic)
    (hdeg : R.natDegree = 2) : R = X ^ 2 + C (R.coeff 1) * X + C (R.coeff 0) := by
  ext n; rcases n with _ | _ | _ | n
  · simp
  · simp
  · simp [show R.coeff 2 = 1 by rw [← hdeg, coeff_natDegree, hmon.leadingCoeff]]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
private lemma prod_X_sub_C_eq_pronyLinearProd_neg {N : ℕ} (s : Fin N → ℝ) :
    (∏ j : Fin N, (X - C (s j))) = pronyLinearProd (fun j ↦ -s j) := by
  rw [pronyLinearProd_def]; exact Finset.prod_congr rfl fun _ _ ↦ by simp [sub_eq_add_neg]
private lemma coeff_pronyLinearProd_self {N : ℕ} (s : Fin N → ℝ) :
    (pronyLinearProd s).coeff N = 1 := by
  have hd := natDegree_pronyLinearProd s; have hc := coeff_natDegree (p := pronyLinearProd s)
  rw [hd] at hc; rw [hc, (monic_pronyLinearProd s).leadingCoeff]
private lemma coeff_X_mul_pronyLinearProd_eq_sum {N : ℕ} (s : Fin N → ℝ) :
    (X * pronyLinearProd s).coeff N = ∑ j, s j := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [pronyLinearProd_def]
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
    rw [coeff_X_mul]; simpa using coeff_pronyLinearProd_pred (Nat.succ_pos M) s
private lemma coeff_X_sq_mul_pronyLinearProd_eq_pair_sum {N : ℕ} (s : Fin N → ℝ) :
    (X ^ 2 * pronyLinearProd s).coeff N =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), s p.1 * s p.2 := by
  by_cases hN₂ : 2 ≤ N
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN₂
    rw [mul_comm (X ^ 2), coeff_mul_X_pow, pronyLinearProd_def,
      Finset.prod_X_add_C_coeff Finset.univ s (by simp),
      show (Finset.univ : Finset (Fin (M + 2))).card - M = 2 by simp]
    symm; refine Finset.sum_bij (fun p _ ↦ {p.1, p.2}) (fun p hp ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Finset.card_pair (Finset.mem_filter.mp hp).2.ne⟩)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun t ht ↦ ?_)
      (fun p hp ↦ (Finset.prod_pair (Finset.mem_filter.mp hp).2.ne).symm)
    · have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
      have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin (M + 2))) := heq ▸ Finset.mem_insert_self _ _
      have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin (M + 2))) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
      · exact ((h11.trans h21.symm ▸ h1).false).elim
      · exact Prod.ext h11 h22
      · exact (lt_asymm (h12 ▸ h21 ▸ h1) h2).elim
      · exact ((h12.trans h22.symm ▸ h1).false).elim
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp ht).2
      exact (lt_or_gt_of_ne huv).elim
        (fun hlt ↦ ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
        (fun hgt ↦ ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm v u⟩)
  · have hfilt : (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, Fin.lt_def]; have := p.1.isLt; have := p.2.isLt; omega
    rw [hfilt, Finset.sum_empty]; rcases (show N = 0 ∨ N = 1 by omega) with rfl | rfl
    · simp [pronyLinearProd_def]
    · rw [pronyLinearProd_def, Fin.prod_univ_one]
      have hexp : (X ^ 2 * (X + C (s 0)) : ℝ[X]) = X ^ 3 + C (s 0) * X ^ 2 := by ring
      simp [hexp]
private lemma coeff_ebmLimitPoly_self (D : ℝ) {N : ℕ} (r b : Fin N → ℝ) :
    (ebmLimitPoly D r b).coeff N = D := by
  rw [ebmLimitPoly_def, coeff_sub, coeff_C_mul, coeff_pronyLinearProd_self, mul_one,
    finsetSum_coeff, Finset.sum_eq_zero fun i _ ↦ ?_, sub_zero]
  rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt
    (by rw [natDegree_pronyEraseProd]; exact Nat.sub_lt i.pos zero_lt_one), mul_zero]

section ResidualQuad
variable (D : ℝ) {N : ℕ} {r b : Fin N → ℝ} {k : ℕ}
/-- Exact polynomial factorization $(2k - 1)^2 P_N^k = (\prod_{j=1}^N (X - a_j^k)) Q_N^k$. -/
theorem C_mul_ebmCharPoly_eq_prod_mul_ebmCharResidualQuad (hk : 1 ≤ k) (hr : StrictMono r)
    (hb : ∀ i, 0 < b i) : C ((ebmModeFreq k) ^ 2) * ebmCharPoly D r b k =
      (∏ j : Fin N, (X - C (ebmCharRealRoot D r b k j))) * ebmCharResidualQuad D r b k := by
  set Q := ∏ j : Fin N, (X - C (ebmCharRealRoot D r b k j))
  have hQ_monic : Q.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hdvd : Q ∣ C ((ebmModeFreq k) ^ 2) * ebmCharPoly D r b k :=
    Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C
      (ebmCharRealRoot_strictAnti D hk hr hb).injective) fun j ↦ dvd_iff_isRoot.mpr (by
        rw [IsRoot.def, eval_mul, eval_C, eval_ebmCharPoly_ebmCharRealRoot D hk hr hb j, mul_zero])
  have hdiv := modByMonic_add_div (C ((ebmModeFreq k) ^ 2) * ebmCharPoly D r b k) Q
  rw [(modByMonic_eq_zero_iff_dvd hQ_monic).mpr hdvd, zero_add, ← ebmCharResidualQuad_def] at hdiv
  exact hdiv.symm
/-- Exact polynomial factorization $P_N^k = (2k - 1)^{-2} (\prod_{j=1}^N (X - a_j^k)) Q_N^k$. -/
theorem ebmCharPoly_eq_C_mul_prod_mul_ebmCharResidualQuad (hk : 1 ≤ k) (hr : StrictMono r)
    (hb : ∀ i, 0 < b i) : ebmCharPoly D r b k = C (((ebmModeFreq k) ^ 2)⁻¹) *
      ((∏ j : Fin N, (X - C (ebmCharRealRoot D r b k j))) * ebmCharResidualQuad D r b k) := by
  rw [← C_mul_ebmCharPoly_eq_prod_mul_ebmCharResidualQuad D hk hr hb, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ (pow_ne_zero 2 (ebmModeFreq_ne_zero hk)), C_1, one_mul]
/-- The residual quadratic factor `ebmCharResidualQuad D r b k` is monic for $k \ge 1$. -/
theorem monic_ebmCharResidualQuad (hk : 1 ≤ k) (hr : StrictMono r) (hb : ∀ i, 0 < b i) :
    (ebmCharResidualQuad D r b k).Monic := by
  have hQ_monic : (∏ j : Fin N, (X - C (ebmCharRealRoot D r b k j))).Monic :=
    monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hP_lead : (C ((ebmModeFreq k) ^ 2) * ebmCharPoly D r b k).leadingCoeff = 1 := by
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_ebmCharPoly D r b hk,
      mul_inv_cancel₀ (pow_ne_zero 2 (ebmModeFreq_ne_zero hk))]
  rw [C_mul_ebmCharPoly_eq_prod_mul_ebmCharResidualQuad D hk hr hb, leadingCoeff_mul,
    hQ_monic.leadingCoeff, one_mul] at hP_lead; exact hP_lead
/-- Explicit expansion $Q_N^k(X) = X^2 - 2 p^k X + c^k$ of `ebmCharResidualQuad D r b k`. -/
theorem ebmCharResidualQuad_eq (hk : 1 ≤ k) (hr : StrictMono r) (hb : ∀ i, 0 < b i) :
    ebmCharResidualQuad D r b k =
      X ^ 2 - C (2 * ebmCharRealPart D r b k) * X + C (ebmCharQuadConst D r b k) := by
  have hR_exp := eq_X_sq_add_C_mul_X_add_C_of_monic_deg_two
    (monic_ebmCharResidualQuad D hk hr hb) (natDegree_ebmCharResidualQuad D r b hk)
  have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff (N + 1))
    (C_mul_ebmCharPoly_eq_prod_mul_ebmCharResidualQuad D hk hr hb)
  have hlhs : (C ((ebmModeFreq k) ^ 2) * ebmCharPoly D r b k).coeff (N + 1) = ∑ j, r j := by
    rw [coeff_C_mul, coeff_ebmCharPoly_add_one, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 (ebmModeFreq_ne_zero hk)), one_mul]
  set Q := pronyLinearProd (fun j ↦ -ebmCharRealRoot D r b k j)
  have hQ_coeffN1 : Q.coeff (N + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pronyLinearProd]; omega)
  have hrhs : ((∏ j : Fin N, (X - C (ebmCharRealRoot D r b k j))) *
        ebmCharResidualQuad D r b k).coeff (N + 1) =
      -(∑ j, ebmCharRealRoot D r b k j) + (ebmCharResidualQuad D r b k).coeff 1 := by
    conv_lhs => rw [prod_X_sub_C_eq_pronyLinearProd_neg, hR_exp]
    have hexp : Q * (X ^ 2 + C ((ebmCharResidualQuad D r b k).coeff 1) * X +
          C ((ebmCharResidualQuad D r b k).coeff 0)) =
        X * (X * Q) + C ((ebmCharResidualQuad D r b k).coeff 1) * (Q * X) +
          C ((ebmCharResidualQuad D r b k).coeff 0) * Q := by ring
    rw [hexp, coeff_add, coeff_add, coeff_X_mul, coeff_X_mul_pronyLinearProd_eq_sum,
      Finset.sum_neg_distrib, coeff_C_mul, coeff_mul_X, coeff_pronyLinearProd_self, mul_one,
      coeff_C_mul, hQ_coeffN1, mul_zero, add_zero]
  rw [hlhs, hrhs] at hcoeff
  have hc1 : (ebmCharResidualQuad D r b k).coeff 1 = -(2 * ebmCharRealPart D r b k) := by
    rw [ebmCharRealPart_def]; linarith
  rw [hR_exp, hc1, C_neg, neg_mul, ← sub_eq_add_neg, ← ebmCharQuadConst_def]
/-- Degree-$N$ Vieta identity relating `ebmCharQuadConst`, `ebmCharRealPart`, and $D(2k-1)^2$. -/
theorem ebmCharQuadConst_add_vieta_eq (hk : 1 ≤ k) (hr : StrictMono r) (hb : ∀ i, 0 < b i) :
    ebmCharQuadConst D r b k + 2 * ebmCharRealPart D r b k * (∑ j, ebmCharRealRoot D r b k j) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          ebmCharRealRoot D r b k p.1 * ebmCharRealRoot D r b k p.2) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), r p.1 * r p.2) +
        D * (ebmModeFreq k) ^ 2 := by
  set S := Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2
  have hfac := congrArg (fun p : ℝ[X] ↦ p.coeff N)
    (C_mul_ebmCharPoly_eq_prod_mul_ebmCharResidualQuad D hk hr hb)
  have hlhs : (C ((ebmModeFreq k) ^ 2) * ebmCharPoly D r b k).coeff N =
      (∑ p ∈ S, r p.1 * r p.2) + D * (ebmModeFreq k) ^ 2 := by
    rw [ebmCharPoly_eq_ebmLimitPoly_add, mul_add, ← mul_assoc, ← C_mul,
      mul_inv_cancel₀ (pow_ne_zero 2 (ebmModeFreq_ne_zero hk)), C_1, one_mul, coeff_add,
      coeff_C_mul, coeff_ebmLimitPoly_self, coeff_X_sq_mul_pronyLinearProd_eq_pair_sum]; ring
  set Q := pronyLinearProd (fun j ↦ -ebmCharRealRoot D r b k j)
  have hrhs : ((∏ j : Fin N, (X - C (ebmCharRealRoot D r b k j))) *
        ebmCharResidualQuad D r b k).coeff N =
      ebmCharQuadConst D r b k + 2 * ebmCharRealPart D r b k * (∑ j, ebmCharRealRoot D r b k j) +
        ∑ p ∈ S, ebmCharRealRoot D r b k p.1 * ebmCharRealRoot D r b k p.2 := by
    rw [prod_X_sub_C_eq_pronyLinearProd_neg, ebmCharResidualQuad_eq D hk hr hb]
    have hexp : Q * (X ^ 2 - C (2 * ebmCharRealPart D r b k) * X + C (ebmCharQuadConst D r b k)) =
        X ^ 2 * Q - C (2 * ebmCharRealPart D r b k) * (X * Q) +
          C (ebmCharQuadConst D r b k) * Q := by ring
    rw [hexp, coeff_add, coeff_sub, coeff_X_sq_mul_pronyLinearProd_eq_pair_sum, coeff_C_mul,
      coeff_X_mul_pronyLinearProd_eq_sum, Finset.sum_neg_distrib, coeff_C_mul,
      coeff_pronyLinearProd_self, mul_one,
      Finset.sum_congr rfl (fun _ _ ↦ neg_mul_neg _ _ : ∀ p ∈ S,
        -ebmCharRealRoot D r b k p.1 * -ebmCharRealRoot D r b k p.2 =
          ebmCharRealRoot D r b k p.1 * ebmCharRealRoot D r b k p.2)]; ring
  rw [hlhs, hrhs] at hfac; exact hfac.symm
/-- Strict strip bounds $(-r_N - a_1^k) / 2 < p^k < (-r_1 - a_1^k) / 2$ whenever $2 \le N$. -/
theorem ebmCharRealPart_mem_Ioo (hN₂ : 2 ≤ N) (hk : 1 ≤ k) (hr : StrictMono r) (hb : ∀ i, 0 < b i) :
    (-r ⟨N - 1, by omega⟩ - ebmCharRealRoot D r b k ⟨0, by omega⟩) / 2 < ebmCharRealPart D r b k ∧
      ebmCharRealPart D r b k < (-r ⟨0, by omega⟩ - ebmCharRealRoot D r b k ⟨0, by omega⟩) / 2 := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' hN₂; set M := L + 1
  have h2 := Fin.sum_univ_succ (ebmCharRealRoot D r b k)
  have hd₁ : 2 * ebmCharRealPart D r b k = (-r (Fin.last M) - ebmCharRealRoot D r b k 0) +
      ∑ m : Fin M, (-r m.castSucc - ebmCharRealRoot D r b k m.succ) := by
    rw [ebmCharRealPart_def, Fin.sum_univ_castSucc r, h2, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]; ring
  have hd₂ : 2 * ebmCharRealPart D r b k = (-r 0 - ebmCharRealRoot D r b k 0) +
      ∑ m : Fin M, (-r m.succ - ebmCharRealRoot D r b k m.succ) := by
    rw [ebmCharRealPart_def, Fin.sum_univ_succ r, h2, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]; ring
  have hlow := Finset.sum_pos (fun m _ ↦ show 0 < -r m.castSucc - ebmCharRealRoot D r b k m.succ by
    linarith [ebmCharRealRoot_lt_neg_rate D hk hr hb (Fin.castSucc_lt_succ (i := m))])
    ⟨(0 : Fin M), Finset.mem_univ _⟩
  have hhigh := Finset.sum_neg (fun m _ ↦ show -r m.succ - ebmCharRealRoot D r b k m.succ < 0 by
    linarith [neg_rate_lt_ebmCharRealRoot D hk hr hb m.succ]) ⟨(0 : Fin M), Finset.mem_univ _⟩
  have hlast : (⟨L + 2 - 1, by omega⟩ : Fin (M + 1)) = Fin.last M := by ext; simp [M]
  change (-r ⟨L + 2 - 1, by omega⟩ - ebmCharRealRoot D r b k 0) / 2 < ebmCharRealPart D r b k ∧
    ebmCharRealPart D r b k < (-r 0 - ebmCharRealRoot D r b k 0) / 2
  rw [hlast]; exact ⟨by linarith, by linarith⟩
/-- Non-strict strip bounds $(-r_N - a_1^k) / 2 \le p^k \le (-r_1 - a_1^k) / 2$ for $N \ge 1$. -/
theorem ebmCharRealPart_mem_Icc (hN : 1 ≤ N) (hk : 1 ≤ k) (hr : StrictMono r) (hb : ∀ i, 0 < b i) :
    (-r ⟨N - 1, by omega⟩ - ebmCharRealRoot D r b k ⟨0, hN⟩) / 2 ≤ ebmCharRealPart D r b k ∧
      ebmCharRealPart D r b k ≤ (-r ⟨0, hN⟩ - ebmCharRealRoot D r b k ⟨0, hN⟩) / 2 := by
  rcases (show N = 1 ∨ 2 ≤ N by omega) with rfl | hN₂
  · rw [ebmCharRealPart_def, Fin.sum_univ_one, Fin.sum_univ_one]
    change (-r 0 - ebmCharRealRoot D r b k 0) / 2 ≤ _ ∧ _ ≤ (-r 0 - ebmCharRealRoot D r b k 0) / 2
    constructor <;> linarith
  · have h := ebmCharRealPart_mem_Ioo D hN₂ hk hr hb; exact ⟨h.1.le, h.2.le⟩

end ResidualQuad
private lemma roots_C_mul_prod_mul_pair {K : Type*} [Field K] {c : K} (hc : c ≠ 0) {N : ℕ}
    (s : Fin N → K) (z₁ z₂ : K) :
    (C c * ((∏ j : Fin N, (X - C (s j))) * ((X - C z₁) * (X - C z₂)))).roots =
      Finset.univ.val.map s + {z₁, z₂} := by
  classical
  have hQ_mon := monic_prod_of_monic Finset.univ (fun j : Fin N ↦ X - C (s j)) fun _ _ ↦
    monic_X_sub_C _; have hZ_ne := mul_ne_zero (X_sub_C_ne_zero z₁) (X_sub_C_ne_zero z₂)
  rw [roots_C_mul _ hc, roots_mul (mul_ne_zero hQ_mon.ne_zero hZ_ne), roots_prod _ _ hQ_mon.ne_zero,
    roots_mul hZ_ne, roots_X_sub_C, roots_X_sub_C, Multiset.singleton_add, Multiset.insert_eq_cons]
  congr 1; simp_rw [roots_X_sub_C]; exact Multiset.bind_singleton _ _
/-- Complete $(N + 2)$-root complex decomposition of `ebmCharPoly D r b k` for $N \ge 1$, $D > 0$,
$k \ge 1$, `StrictMono r`, and $b_i > 0$: the two residual roots are either both real in
$(-r_N, a_1^k]$ (in $(-r_N, a_1^k)$ when real roots are simple) or a conjugate pair in
`ebmClosedRootStrip` (in `ebmRootStrip` when $2 \le N$). -/
theorem exists_ebmCharPoly_complex_roots {N : ℕ} (hN : 1 ≤ N) {D : ℝ} (hD : 0 < D)
    {r b : Fin N → ℝ} {k : ℕ} (hk : 1 ≤ k) (hr : StrictMono r) (hb : ∀ i, 0 < b i) : ∃ z₁ z₂ : ℂ,
      ((ebmCharPoly D r b k).map (algebraMap ℝ ℂ)).roots =
          Finset.univ.val.map (fun j ↦ (ebmCharRealRoot D r b k j : ℂ)) + {z₁, z₂} ∧
        (ebmCharResidualQuad D r b k).map (algebraMap ℝ ℂ) = (X - C z₁) * (X - C z₂) ∧
        ((∃ x₁ x₂ : ℝ, x₁ ∈ Set.Ioc (-r ⟨N - 1, by omega⟩) (ebmCharRealRoot D r b k ⟨0, hN⟩) ∧
            x₂ ∈ Set.Ioc (-r ⟨N - 1, by omega⟩) (ebmCharRealRoot D r b k ⟨0, hN⟩) ∧
            (((ebmCharPoly D r b k).roots).Nodup →
              x₁ ∈ Set.Ioo (-r ⟨N - 1, by omega⟩) (ebmCharRealRoot D r b k ⟨0, hN⟩) ∧
              x₂ ∈ Set.Ioo (-r ⟨N - 1, by omega⟩) (ebmCharRealRoot D r b k ⟨0, hN⟩)) ∧
            z₁ = x₁ ∧ z₂ = x₂) ∨
          (z₂ = starRingEnd ℂ z₁ ∧ 0 < z₁.im ∧ z₁.re = ebmCharRealPart D r b k ∧
            z₁ ∈ ebmClosedRootStrip hN r (ebmCharRealRoot D r b k ⟨0, hN⟩) ∧
            z₂ ∈ ebmClosedRootStrip hN r (ebmCharRealRoot D r b k ⟨0, hN⟩) ∧
            (2 ≤ N → z₁ ∈ ebmRootStrip hN r (ebmCharRealRoot D r b k ⟨0, hN⟩) ∧
              z₂ ∈ ebmRootStrip hN r (ebmCharRealRoot D r b k ⟨0, hN⟩)))) := by
  have hroots_of_quad : ∀ {z₁ z₂ : ℂ},
      (ebmCharResidualQuad D r b k).map (algebraMap ℝ ℂ) = (X - C z₁) * (X - C z₂) →
      ((ebmCharPoly D r b k).map (algebraMap ℝ ℂ)).roots =
        Finset.univ.val.map (fun j ↦ (ebmCharRealRoot D r b k j : ℂ)) + {z₁, z₂} := fun hq ↦ by
    have hfac := congrArg (Polynomial.map (algebraMap ℝ ℂ))
      (ebmCharPoly_eq_C_mul_prod_mul_ebmCharResidualQuad D hk hr hb)
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_sub,
      Polynomial.map_X, Complex.coe_algebraMap] at hfac
    rw [hfac, hq]; exact roots_C_mul_prod_mul_pair
      (Complex.ofReal_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 (ebmModeFreq_ne_zero hk)))) _ _ _
  set p := ebmCharRealPart D r b k; set c := ebmCharQuadConst D r b k; set Δ := p ^ 2 - c
  rcases le_or_gt 0 Δ with hΔ | hΔ
  · let x₁ : ℝ := p + Real.sqrt Δ; let x₂ : ℝ := p - Real.sqrt Δ
    have hR_real : ebmCharResidualQuad D r b k = (X - C x₁) * (X - C x₂) := by
      rw [ebmCharResidualQuad_eq D hk hr hb]
      have hprod : x₁ * x₂ = c := by dsimp [x₁, x₂, Δ]; nlinarith [Real.sq_sqrt hΔ]
      have hsum : x₁ + x₂ = 2 * p := by simp [x₁, x₂]; ring
      change X ^ 2 - C (2 * p) * X + C c = _; rw [← hsum, ← hprod]; simp [C_add, C_mul]; ring
    have hquad_C : (ebmCharResidualQuad D r b k).map (algebraMap ℝ ℂ) =
        (X - C (x₁ : ℂ)) * (X - C (x₂ : ℂ)) := by rw [hR_real]; simp [Complex.coe_algebraMap]
    have hm₁ := mem_Ioc_of_eval_ebmCharPoly_eq_zero hN hD.le hk hr hb (x := x₁)
      (by rw [ebmCharPoly_eq_C_mul_prod_mul_ebmCharResidualQuad D hk hr hb, hR_real]; simp)
    have hm₂ := mem_Ioc_of_eval_ebmCharPoly_eq_zero hN hD.le hk hr hb (x := x₂)
      (by rw [ebmCharPoly_eq_C_mul_prod_mul_ebmCharResidualQuad D hk hr hb, hR_real]; simp)
    refine ⟨x₁, x₂, hroots_of_quad hquad_C, hquad_C,
      Or.inl ⟨x₁, x₂, hm₁, hm₂, fun hnd ↦ ?_, rfl, rfl⟩⟩
    rw [ebmCharPoly_eq_C_mul_prod_mul_ebmCharResidualQuad D hk hr hb, hR_real,
      roots_C_mul_prod_mul_pair (inv_ne_zero (pow_ne_zero 2 (ebmModeFreq_ne_zero hk)))] at hnd
    have hdisj := (Multiset.nodup_add.mp hnd).2.2
    have ha₀_mem : ebmCharRealRoot D r b k ⟨0, hN⟩ ∈
        Finset.univ.val.map (ebmCharRealRoot D r b k) :=
      Multiset.mem_map.mpr ⟨⟨0, hN⟩, Finset.mem_univ_val _, rfl⟩
    exact ⟨⟨hm₁.1, lt_of_le_of_ne hm₁.2 fun heq ↦
        Multiset.disjoint_left.mp hdisj (heq ▸ ha₀_mem) (by simp)⟩,
      ⟨hm₂.1, lt_of_le_of_ne hm₂.2 fun heq ↦
        Multiset.disjoint_left.mp hdisj (heq ▸ ha₀_mem) (by simp)⟩⟩
  · have hc_sub : 0 < c - p ^ 2 := by simp [Δ] at hΔ; linarith
    let q : ℝ := Real.sqrt (c - p ^ 2)
    let z₁ : ℂ := (p : ℂ) + (q : ℂ) * Complex.I; let z₂ : ℂ := starRingEnd ℂ z₁
    have hquad_C : (ebmCharResidualQuad D r b k).map (algebraMap ℝ ℂ) =
        (X - C z₁) * (X - C z₂) := by
      rw [ebmCharResidualQuad_eq D hk hr hb]
      simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap]
      have hz_sum : z₁ + z₂ = ((2 * p : ℝ) : ℂ) := by simp [z₁, z₂, map_add, map_mul]; ring
      have hz_prod : z₁ * z₂ = (c : ℂ) := by
        have hsq : (q : ℂ) ^ 2 = (c : ℂ) - (p : ℂ) ^ 2 := by exact_mod_cast Real.sq_sqrt hc_sub.le
        simp only [z₁, z₂, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        linear_combination -(q : ℂ) ^ 2 * Complex.I_sq + hsq
      change X ^ 2 - C ((2 * p : ℝ) : ℂ) * X + C (c : ℂ) = _
      rw [← hz_sum, ← hz_prod]; simp [C_add, C_mul]; ring
    have hre₁ : z₁.re = p := by simp [z₁]
    have hre₂ : z₂.re = p := by simp [z₂, z₁]
    have him₁ : z₁.im = q := by simp [z₁]
    have hIcc := ebmCharRealPart_mem_Icc D hN hk hr hb
    refine ⟨z₁, z₂, hroots_of_quad hquad_C, hquad_C, Or.inr ⟨rfl, him₁ ▸ Real.sqrt_pos.mpr hc_sub,
      hre₁, by rw [mem_ebmClosedRootStrip_iff, hre₁]; exact hIcc,
      by rw [mem_ebmClosedRootStrip_iff, hre₂]; exact hIcc, fun hN₂ ↦ ?_⟩⟩
    have hIoo := ebmCharRealPart_mem_Ioo D hN₂ hk hr hb
    exact ⟨by rw [mem_ebmRootStrip_iff, hre₁]; exact hIoo,
      by rw [mem_ebmRootStrip_iff, hre₂]; exact hIoo⟩
/-! ### Source-errata counterexamples for mode-$k$ root localization -/

private lemma ebmCharPoly_fin_one_eq (D r₀ b₀ : ℝ) :
    ebmCharPoly D ![r₀] ![b₀] 1 = (C D + X ^ 2) * (X + C r₀) - C b₀ := by
  rw [ebmCharPoly_def, pronyLinearProd_def, Fin.prod_univ_one, Fin.sum_univ_one,
    pronyEraseProd_def, Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton,
    Finset.prod_empty, ebmModeFreq_def]
  simp only [Matrix.cons_val_zero, Nat.cast_one]; norm_num
/-- Counterexample for $N = 1$ ($k = 1$, $D = 5$, $r = (2)$, $b = (10)$):
$P_1^1(X) = X^3 + 2X^2 + 5X$ has unique real root $0 > -2$ and non-real roots $-1 \pm 2i$, while
`ebmRootStrip` is empty. -/
theorem ebm_errata_lem4_2_N_eq_one_strip_empty :
    (0 : ℝ) < 5 ∧ StrictMono (![2] : Fin 1 → ℝ) ∧
      (∀ i, 0 < (![2] : Fin 1 → ℝ) i) ∧ (∀ i, 0 < (![10] : Fin 1 → ℝ) i) ∧ 1 ≤ 1 ∧
      ebmCharPoly 5 ![2] ![10] 1 = X ^ 3 + C 2 * X ^ 2 + C 5 * X ∧
      ebmCharRealRoot 5 ![2] ![10] 1 0 = 0 ∧
      aeval (-1 + 2 * Complex.I) (ebmCharPoly 5 ![2] ![10] 1) = 0 ∧
      aeval (-1 - 2 * Complex.I) (ebmCharPoly 5 ![2] ![10] 1) = 0 ∧
      ebmRootStrip (le_refl 1) ![2] 0 = ∅ ∧
      (-1 + 2 * Complex.I) ∉
        ebmRootStrip (le_refl 1) ![2] 0 ∪ (((↑) : ℝ → ℂ) '' Set.Ioo (-2) 0) := by
  have hpoly : ebmCharPoly 5 ![2] ![10] 1 = X ^ 3 + C 2 * X ^ 2 + C 5 * X := by
    rw [ebmCharPoly_fin_one_eq]; simp only [map_ofNat]; ring
  have hroot0 : ebmCharRealRoot 5 ![2] ![10] 1 0 = 0 := by
    have hev := eval_ebmCharPoly_ebmCharRealRoot 5 (r := ![2]) (b := ![10]) (le_refl 1)
      (fun _ _ hij ↦ by omega) (fun i ↦ by fin_cases i; norm_num) 0
    rw [hpoly] at hev; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hev
    exact (mul_eq_zero.mp (show _ * ((ebmCharRealRoot 5 ![2] ![10] 1 0 + 1) ^ 2 + 4) = 0 by
      linarith)).resolve_right fun hq ↦
        by nlinarith [sq_nonneg (ebmCharRealRoot 5 ![2] ![10] 1 0 + 1)]
  have hc : ∀ s : ℂ, s ^ 2 = -4 → aeval (-1 + s) (ebmCharPoly 5 ![2] ![10] 1) = 0 := fun s hs ↦ by
    rw [hpoly]; simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap]
    push_cast; linear_combination (-1 + s) * hs
  refine ⟨by norm_num, fun _ _ hij ↦ by omega, fun i ↦ by fin_cases i; norm_num,
    fun i ↦ by fin_cases i; norm_num, le_rfl, hpoly, hroot0,
    hc (2 * Complex.I) (by rw [mul_pow, Complex.I_sq]; norm_num),
    by simpa [sub_eq_add_neg] using
      hc (-(2 * Complex.I)) (by rw [neg_sq, mul_pow, Complex.I_sq]; norm_num),
    ebmRootStrip_eq_empty_of_one ![2] 0, ?_⟩
  rw [ebmRootStrip_eq_empty_of_one, Set.empty_union]
  rintro ⟨x, _, hxc⟩; have him := congrArg Complex.im hxc; simp at him
/-- Counterexample for $N = 2$ ($k = 1$, $D = 92$, $r = (20, 30)$, $b = (5184/10, 18816/10)$):
$P_2^1(X) = (X + 28)(X + 18)(X + 2)^2$ has a double root at its maximal real root $a_1^1 = -2$,
forcing a residual real root onto the right endpoint $a_1$. -/
theorem ebm_errata_lem4_2_double_top_root :
    let r : Fin 2 → ℝ := ![20, 30]; let b : Fin 2 → ℝ := ![5184 / 10, 18816 / 10]
    2 ≤ 2 ∧ (0 : ℝ) < 92 ∧ StrictMono r ∧ (∀ i, 0 < r i) ∧ (∀ i, 0 < b i) ∧ 1 ≤ 1 ∧
      ebmCharPoly 92 r b 1 = (X + C 28) * (X + C 18) * (X + C 2) ^ 2 ∧
      ebmCharRealRoot 92 r b 1 0 = -2 ∧
      (-2 : ℂ) ∉ ebmRootStrip (by decide) r (ebmCharRealRoot 92 r b 1 0) ∪
        (((↑) : ℝ → ℂ) '' Set.Ioo (-r 1) (ebmCharRealRoot 92 r b 1 0)) ∧
      (¬ ∃ (a : Fin 2 → ℝ) (z₁ z₂ : ℂ), -r 1 < a 1 ∧ a 1 < -r 0 ∧ -r 0 < a 0 ∧
        ((ebmCharPoly 92 r b 1).map (algebraMap ℝ ℂ)).roots = {(a 0 : ℂ), (a 1 : ℂ), z₁, z₂} ∧
        z₁ ∈ {z ∈ ebmRootStrip (by decide) r (a 0) | z.im ≠ 0} ∪
          (((↑) : ℝ → ℂ) '' Set.Ioo (-r 1) (a 0)) ∧
        z₂ ∈ {z ∈ ebmRootStrip (by decide) r (a 0) | z.im ≠ 0} ∪
          (((↑) : ℝ → ℂ) '' Set.Ioo (-r 1) (a 0))) := by
  dsimp only; set r : Fin 2 → ℝ := ![20, 30]; set b : Fin 2 → ℝ := ![5184 / 10, 18816 / 10]
  have hr : StrictMono r := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [r] at hij ⊢; norm_num
  have hr_pos : ∀ i, 0 < r i := fun i ↦ by fin_cases i <;> simp [r]
  have hb_pos : ∀ i, 0 < b i := fun i ↦ by fin_cases i <;> simp [b]
  have hpoly : ebmCharPoly 92 r b 1 = (X + C 28) * (X + C 18) * (X + C 2) ^ 2 := by
    refine mul_left_cancel₀ (C_ne_zero.mpr (by norm_num : (10 : ℝ) ≠ 0)) ?_
    rw [ebmCharPoly_def, pronyLinearProd_def, Fin.prod_univ_two, Fin.sum_univ_two,
      pronyEraseProd_def, pronyEraseProd_def, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
      show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.prod_singleton,
      Finset.prod_singleton, ebmModeFreq_def]
    simp only [r, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Nat.cast_one]
    have hlin : C (10 : ℝ) * (C (5184 / 10) * (X + C 30) + C (18816 / 10) * (X + C 20)) =
        C 5184 * (X + C 30) + C 18816 * (X + C 20) := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]; norm_num
    rw [mul_sub, hlin]; norm_num; simp only [map_ofNat]; ring
  have hroots_C : ((ebmCharPoly 92 r b 1).map (algebraMap ℝ ℂ)).roots =
      {(-28 : ℂ), -18, -2, -2} := by
    have hmap : (ebmCharPoly 92 r b 1).map (algebraMap ℝ ℂ) =
        C 1 * ((∏ j : Fin 2, (X - C ((![-28, -18] : Fin 2 → ℂ) j))) *
          ((X - C (-2)) * (X - C (-2)))) := by
      rw [hpoly]; simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add,
        Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap, Fin.prod_univ_two, C_1, one_mul]
      push_cast; simp only [map_ofNat, map_neg]; ring
    rw [hmap, roots_C_mul_prod_mul_pair one_ne_zero]
    rw [show (Finset.univ : Finset (Fin 2)).val = {(0 : Fin 2), 1} by decide]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Matrix.cons_val_zero, Matrix.cons_val_one, Multiset.cons_add, Multiset.singleton_add]
  have ha0 : ebmCharRealRoot 92 r b 1 0 = -2 := by
    have hge : -2 ≤ ebmCharRealRoot 92 r b 1 0 := le_ebmCharRealRoot_zero_of_eval_eq_zero 92
      (by decide) r b (le_refl 1) (x := -2) (by rw [hpoly]; simp)
    have hev0 := eval_ebmCharPoly_ebmCharRealRoot 92 (le_refl 1) hr hb_pos 0
    rw [hpoly] at hev0; simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C] at hev0
    rcases mul_eq_zero.mp hev0 with h18 | h2
    · rcases mul_eq_zero.mp h18 with h28 | h18' <;> linarith
    · linarith [eq_zero_of_pow_eq_zero h2]
  refine ⟨le_rfl, by norm_num, hr, hr_pos, hb_pos, le_rfl, hpoly, ha0, ?_, ?_⟩
  · rw [ha0]; rintro (hstrip | ⟨x, hx, hxc⟩)
    · have h2 := (mem_ebmRootStrip_iff _ _ _ _).mp hstrip |>.2
      simp [r] at h2; norm_num at h2
    · exact hx.2.ne (by exact_mod_cast hxc)
  · rintro ⟨a, z₁, z₂, _, ha1_lt, _, hrt, hz₁, hz₂⟩; rw [hroots_C] at hrt
    have hmem_le : ∀ w ∈ ({(-28 : ℂ), -18, -2, -2} : Multiset ℂ), w.im = 0 ∧ w.re ≤ -2 := by
      intro w hw
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at hw
      rcases hw with rfl | rfl | rfl <;> simp <;> norm_num
    have hx₁ := hz₁.resolve_left fun h ↦ h.2 (hmem_le z₁ (by rw [hrt]; simp)).1
    have hx₂ := hz₂.resolve_left fun h ↦ h.2 (hmem_le z₂ (by rw [hrt]; simp)).1
    have ha0_le : a 0 ≤ -2 := by simpa using (hmem_le (a 0) (by rw [hrt]; simp)).2
    have hz_eq : z₁ = -2 ∨ z₂ = -2 := by classical
      have hv_ne : (-2 : ℂ) ≠ a 1 := fun h ↦ by
        simp [r] at ha1_lt; linarith [show a 1 = -2 by exact_mod_cast h.symm]
      by_contra hne; push Not at hne; have hcnt := congrArg (Multiset.count (-2 : ℂ)) hrt
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, hv_ne,
        hne.1.symm, hne.2.symm, ↓reduceIte] at hcnt; norm_num at hcnt; split_ifs at hcnt; omega
    rcases hz_eq with rfl | rfl
    · obtain ⟨x, hx, hxc⟩ := hx₁; linarith [hx.2, show x = -2 by exact_mod_cast hxc]
    · obtain ⟨x, hx, hxc⟩ := hx₂; linarith [hx.2, show x = -2 by exact_mod_cast hxc]
/-- Counterexample for $N = 1$ ($k = 1$, $D = 29$, $r = (10)$, $b = (270)$):
$P_1^1(X) = (X + 5)(X + 4)(X + 1)$ has three distinct real roots $-5, -4, -1 \in (-10, \infty)$,
and `ebmCharSecularFun 29 ![10] ![270] 1` is not strictly increasing on $(-10, \infty)$. -/
theorem ebm_errata_lem4_2_three_roots_above_neg_r0 :
    (0 : ℝ) < 29 ∧ StrictMono (![10] : Fin 1 → ℝ) ∧
      (∀ i, 0 < (![10] : Fin 1 → ℝ) i) ∧ (∀ i, 0 < (![270] : Fin 1 → ℝ) i) ∧ 1 ≤ 1 ∧
      ebmCharPoly 29 ![10] ![270] 1 = (X + C 5) * (X + C 4) * (X + C 1) ∧
      (-5 : ℝ) ∈ Set.Ioi (-![10] 0) ∧ (ebmCharPoly 29 ![10] ![270] 1).eval (-5) = 0 ∧
      (-4 : ℝ) ∈ Set.Ioi (-![10] 0) ∧ (ebmCharPoly 29 ![10] ![270] 1).eval (-4) = 0 ∧
      (-1 : ℝ) ∈ Set.Ioi (-![10] 0) ∧ (ebmCharPoly 29 ![10] ![270] 1).eval (-1) = 0 ∧
      ¬ StrictMonoOn (ebmCharSecularFun 29 ![10] ![270] 1) (Set.Ioi (-![10] 0)) := by
  have hpoly : ebmCharPoly 29 ![10] ![270] 1 = (X + C 5) * (X + C 4) * (X + C 1) := by
    rw [ebmCharPoly_fin_one_eq]; simp only [map_ofNat, C_1]; ring
  have hm : ∀ x : ℝ, -10 < x → x ∈ Set.Ioi (-![10] 0) := fun x hx ↦ by simpa using hx
  refine ⟨by norm_num, fun _ _ hij ↦ by omega, fun i ↦ by fin_cases i; norm_num,
    fun i ↦ by fin_cases i; norm_num, le_rfl, hpoly, hm _ (by norm_num), by rw [hpoly]; simp,
    hm _ (by norm_num), by rw [hpoly]; simp, hm _ (by norm_num), by rw [hpoly]; simp,
    fun hmono ↦ ?_⟩
  have hf5 : ebmCharSecularFun 29 ![10] ![270] 1 (-5) = 0 := by
    rw [ebmCharSecularFun_def, Fin.sum_univ_one, ebmModeFreq_def]
    simp only [Matrix.cons_val_zero, Nat.cast_one]; norm_num
  have hf4 : ebmCharSecularFun 29 ![10] ![270] 1 (-4) = 0 := by
    rw [ebmCharSecularFun_def, Fin.sum_univ_one, ebmModeFreq_def]
    simp only [Matrix.cons_val_zero, Nat.cast_one]; norm_num
  linarith [hmono (hm _ (by norm_num)) (hm _ (by norm_num)) (by norm_num : (-5 : ℝ) < -4)]
end
end Papers.arxiv_2509_16714

end
