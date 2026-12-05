module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Zhenlu Wang, "Interpolated
   multiple $t$-values of general level with fixed weight, depth and height", arXiv:2504.14599,
   https://arxiv.org/abs/2504.14599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2504_14599.Defs
public import Papers.arxiv_2504_14599.Indices

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic
import Papers.arxiv_2504_14599.Convergence
import Papers.arxiv_2504_14599.HypergeometricIdentities
import Papers.arxiv_2504_14599.MainTheorems

/-!
# Weighted Sum Formulas for Interpolated Multiple $t$-Values

This module formalizes the weighted sum generating function, its explicit coefficient extraction,
and low-weight evaluations from Zhonghua Li and Zhenlu Wang, *Interpolated multiple $t$-values of
general level with fixed weight, depth and height* (`arXiv:2504.14599`, Section 3.2), all under
standard Lean axioms:

* `admissibleIndexSetDepth`: the finite set $I_0(k, n)$ of admissible indices of fixed weight $k$
  and depth $n$, its partition by height, and explicit evaluations for weights $2, 3, 4$.
* `weighted_sum_uv_eq_w_sq`: the general-$N$ generating function obtained by specializing
  Theorem 2.1 to $uv = w^2$.
* `counterexample_main_tex_372`: explicit counterexample showing that the literal misprint
  $t_{2a, a}^r$ on the left-hand side of the general-$N$ intermediate equation fails at
  $(N, a, r, u, v) = (1, 1, 0, 0, 0)$.
* `corollary_3_3`: the weighted sum generating function at level $N = 2a$ obtained via Dixon's
  ${}_3F_2(1)$ summation formula and Legendre duplication.
* `weightedSumTuples` and `corollary_3_4`: the weighted sum identity for every weight $k \ge 2$
  and complex interpolation parameter $r$, extracted by comparing power-series coefficients.
* `example_3_5_k3` and `example_3_5_k4`: explicit weighted sum formulas at weights $k = 3$ and
  $k = 4$ for classical multiple $t$-values and multiple $t$-star values.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.14599`), Section 3.2
(lines 359–415): the $uv = w^2$ specialization, Corollary 3.3 (Eq. (3.3)), Corollary 3.4, and
Example 3.5.

## Formalization Notes

In `main.tex` (line 372), the intermediate $uv = w^2$ identity
prints $t_{2a, a}^r(\mathbf{k})$ on the left-hand side while keeping general level $N$ on the
right-hand side; the intended left-hand side is $t_{N, a}^r(\mathbf{k})$ (proved in
`weighted_sum_uv_eq_w_sq`, with the literal discrepancy witnessed in `counterexample_main_tex_372`).
-/

public section

namespace Papers.arxiv_2504_14599

open Complex Finset

/-! ### 1. Admissible Index Set of Fixed Weight and Depth $I_0(k, n)$ -/

/-- The finite set $I_0(k, n)$ of all admissible indices of weight `k` and depth `n`. -/
def admissibleIndexSetDepth (k n : ℕ) : Finset (List ℕ) :=
  admissibleWeightDepthSet k n

/-- Definitional expansion of `admissibleIndexSetDepth`. -/
theorem admissibleIndexSetDepth_def (k n : ℕ) :
    admissibleIndexSetDepth k n = admissibleWeightDepthSet k n := by rfl

/-- Membership characterization for `admissibleIndexSetDepth`. -/
@[simp] theorem mem_admissibleIndexSetDepth {k n : ℕ} {idx : List ℕ} :
    idx ∈ admissibleIndexSetDepth k n ↔
      IsAdmissible idx ∧ indexWeight idx = k ∧ indexDepth idx = n :=
  mem_admissibleWeightDepthSet

/-- Decomposition of a sum over $I_0(k, n)$ by height into sums over $I_0(k, n, s)$ for
$1 \le s \le \min(n, k - n)$. -/
theorem sum_admissibleIndexSetDepth_eq_sum_height {M : Type*} [AddCommMonoid M]
    (k n : ℕ) (f : List ℕ → M) :
    (∑ idx ∈ admissibleIndexSetDepth k n, f idx) =
      ∑ s ∈ Finset.Icc 1 (min n (k - n)), ∑ idx ∈ admissibleIndexSet k n s, f idx := by
  rw [admissibleIndexSetDepth_def, admissibleWeightDepthSet_eq_biUnion, Finset.sum_biUnion]
  intro s₁ _ s₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro idx h₁ h₂
  have hs₁ := (mem_admissibleIndexSet.mp h₁).2.2.2
  have hs₂ := (mem_admissibleIndexSet.mp h₂).2.2.2
  exact hne (hs₁.symm.trans hs₂)

/-- Explicit evaluation $I_0(2, 1) = \{(2)\}$. -/
theorem admissibleIndexSetDepth_two_one : admissibleIndexSetDepth 2 1 = {[2]} := by
  ext idx
  simp only [mem_admissibleIndexSetDepth, mem_singleton]
  rcases idx with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp
  · simp; omega
  · simp

/-- Explicit evaluation $I_0(3, 1) = \{(3)\}$. -/
theorem admissibleIndexSetDepth_three_one : admissibleIndexSetDepth 3 1 = {[3]} := by
  ext idx
  simp only [mem_admissibleIndexSetDepth, mem_singleton]
  rcases idx with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp
  · simp; omega
  · simp

/-- Explicit evaluation $I_0(3, 2) = \{(2, 1)\}$. -/
theorem admissibleIndexSetDepth_three_two : admissibleIndexSetDepth 3 2 = {[2, 1]} := by
  ext idx
  simp only [mem_admissibleIndexSetDepth, mem_singleton]
  rcases idx with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · simp
  · simp
  · simp; omega
  · simp

/-- Explicit evaluation $I_0(4, 1) = \{(4)\}$. -/
theorem admissibleIndexSetDepth_four_one : admissibleIndexSetDepth 4 1 = {[4]} := by
  ext idx
  simp only [mem_admissibleIndexSetDepth, mem_singleton]
  rcases idx with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp
  · simp; omega
  · simp

/-- Explicit evaluation $I_0(4, 2) = \{(3, 1), (2, 2)\}$. -/
theorem admissibleIndexSetDepth_four_two : admissibleIndexSetDepth 4 2 = {[3, 1], [2, 2]} := by
  ext idx
  simp only [mem_admissibleIndexSetDepth, mem_insert, mem_singleton]
  rcases idx with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
  · simp
  · simp
  · simp; omega
  · simp

/-- Explicit evaluation $I_0(4, 3) = \{(2, 1, 1)\}$. -/
theorem admissibleIndexSetDepth_four_three : admissibleIndexSetDepth 4 3 = {[2, 1, 1]} := by
  ext idx
  simp only [mem_admissibleIndexSetDepth, mem_singleton]
  rcases idx with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
  · simp
  · simp
  · simp
  · simp; omega
  · simp

/-! ### 2. The $uv = w^2$ Specialization and Counterexample to the Literal Misprint -/

private lemma exists_sq_eq (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  · refine ⟨Complex.exp (Complex.log z / 2), ?_⟩
    rw [← Complex.exp_nat_mul]
    have h2 : ((2 : ℕ) : ℂ) * (Complex.log z / 2) = Complex.log z := by push_cast; ring
    rw [h2, Complex.exp_log hz]

private def heightFiberEquiv :
    {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1} ≃
      Σ p : {p : ℕ × ℕ // p.2 < p.1 ∧ 1 ≤ p.2},
        {s : ℕ // s ∈ Finset.Icc 1 (min p.1.2 (p.1.1 - p.1.2))} where
  toFun t :=
    ⟨⟨(t.1.1, t.1.2.1), by dsimp; omega, by dsimp; omega⟩,
      ⟨t.1.2.2, Finset.mem_Icc.mpr ⟨t.2.2.1, le_min t.2.2.2 (by dsimp; omega)⟩⟩⟩
  invFun q :=
    ⟨(q.1.1.1, q.1.1.2, q.2.1), by
      have hs := Finset.mem_Icc.mp q.2.2
      have hmin := le_min_iff.mp hs.2
      have hp := q.1.2
      dsimp at hp ⊢
      exact ⟨by omega, hs.1, hmin.1⟩⟩
  left_inv t := by rcases t with ⟨⟨k, n, s⟩, h⟩; rfl
  right_inv q := by rcases q with ⟨⟨⟨k, n⟩, hp⟩, ⟨s, hs⟩⟩; rfl

private lemma summable_weighted_sum_uv_norm {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {r u v : ℂ} (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r)
    (huv : ‖u * v‖ < (genRadius r) ^ 2) :
    Summable (fun p : {p : ℕ × ℕ // p.2 < p.1 ∧ 1 ≤ p.2} ↦
      ‖(∑ idx ∈ admissibleIndexSetDepth p.1.1 p.1.2, interpolatedMultipleTValue N a r idx) *
        u ^ (p.1.1 - p.1.2 - 1) * v ^ (p.1.2 - 1)‖) := by
  obtain ⟨w, hw_sq⟩ := exists_sq_eq (u * v)
  have hw : ‖w‖ < genRadius r := by
    have hsq : ‖w‖ ^ 2 < (genRadius r) ^ 2 := by rw [← norm_pow, hw_sq]; exact huv
    have hpos : 0 < genRadius r := genRadius_pos r
    nlinarith [norm_nonneg w]
  have hsum_t := summable_genFunc₀_norm ha1 haN hu hv hw (z := 1) (by simp)
  have hsum_t' : Summable (fun t :
      {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1} ↦
      ‖sumInterpolatedT₀ N a r t.1.1 t.1.2.1 t.1.2.2 *
        u ^ (t.1.1 - t.1.2.1 - 1) * v ^ (t.1.2.1 - 1)‖) := by
    refine hsum_t.congr fun t ↦ ?_
    rw [sumInterpolatedTLog₀_one ha1 haN]
    congr 1
    rcases t with ⟨⟨k, n, s⟩, h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    have hw_pow : w ^ (2 * s - 2) = u ^ (s - 1) * v ^ (s - 1) := by
      rw [show 2 * s - 2 = 2 * (s - 1) by omega, pow_mul, hw_sq, mul_pow]
    rw [hw_pow]
    have hu_exp : u ^ (k - n - s) * u ^ (s - 1) = u ^ (k - n - 1) := by
      rw [← pow_add]; congr 1; omega
    have hv_exp : v ^ (n - s) * v ^ (s - 1) = v ^ (n - 1) := by
      rw [← pow_add]; congr 1; omega
    calc sumInterpolatedT₀ N a r k n s * u ^ (k - n - s) * v ^ (n - s) *
            (u ^ (s - 1) * v ^ (s - 1))
        = sumInterpolatedT₀ N a r k n s * (u ^ (k - n - s) * u ^ (s - 1)) *
            (v ^ (n - s) * v ^ (s - 1)) := by ring
      _ = sumInterpolatedT₀ N a r k n s * u ^ (k - n - 1) * v ^ (n - 1) := by
            rw [hu_exp, hv_exp]
  have hsum_sig := (heightFiberEquiv.symm.summable_iff).mpr hsum_t'
  have hprod := (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mp hsum_sig
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hprod.2
  rw [tsum_fintype]
  simp only [heightFiberEquiv, Equiv.coe_fn_symm_mk]
  rw [Finset.sum_coe_sort (s := Finset.Icc 1 (min p.1.2 (p.1.1 - p.1.2)))
      (f := fun s ↦ ‖sumInterpolatedT₀ N a r p.1.1 p.1.2 s *
        u ^ (p.1.1 - p.1.2 - 1) * v ^ (p.1.2 - 1)‖),
    sum_admissibleIndexSetDepth_eq_sum_height, Finset.sum_mul, Finset.sum_mul]
  simp_rw [← sumInterpolatedT₀_def]
  exact norm_sum_le _ _

/-- General-$N$ generating function obtained by setting $uv = w^2$ in Theorem 2.1:
$$\sum_{k > n \ge 1} \left(\sum_{\mathbf{k} \in I_0(k, n)} t_{N,a}^r(\mathbf{k})\right)
  u^{k-n-1} v^{n-1}
  = \frac{1}{a(a - u - vr)} {}_3F_2\left(\begin{matrix}
      \frac{a - u + v(1 - r)}{N}, \frac{a}{N}, 1 \\
      \frac{a - u - vr}{N} + 1, \frac{a}{N} + 1
    \end{matrix}; 1\right).$$ -/
theorem weighted_sum_uv_eq_w_sq {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (huv : ‖u * v‖ < (genRadius r) ^ 2) :
    (∑' p : {p : ℕ × ℕ // p.2 < p.1 ∧ 1 ≤ p.2},
      (∑ idx ∈ admissibleIndexSetDepth p.1.1 p.1.2, interpolatedMultipleTValue N a r idx) *
        u ^ (p.1.1 - p.1.2 - 1) * v ^ (p.1.2 - 1)) =
      1 / ((a : ℂ) * ((a : ℂ) - u - v * r)) *
        Hypergeometric.generalized
          ![((a : ℂ) - u + v * (1 - r)) / (N : ℂ), (a : ℂ) / (N : ℂ), (1 : ℂ)]
          ![((a : ℂ) - u - v * r) / (N : ℂ) + 1, (a : ℂ) / (N : ℂ) + 1] 1 := by
  obtain ⟨w, hw_sq⟩ := exists_sq_eq (u * v)
  have hw : ‖w‖ < genRadius r := by
    have hsq : ‖w‖ ^ 2 < (genRadius r) ^ 2 := by rw [← norm_pow, hw_sq]; exact huv
    have hpos : 0 < genRadius r := genRadius_pos r
    nlinarith [norm_nonneg w]
  have hthm := theorem_2_1 ha1 haN (r := r) (u := u) (v := v) (w := w)
    (α₁ := u + v * r) (α₂ := 0) (β₁ := -u + v * (1 - r)) (β₂ := 0) hu hv hw
    (by ring) (by rw [hw_sq]; ring) (by ring) (by rw [hw_sq]; ring)
  have hsum_t : Summable (fun t :
      {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1} ↦
      sumInterpolatedT₀ N a r t.1.1 t.1.2.1 t.1.2.2 *
        u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2 - 2)) := by
    refine (summable_genFunc₀_norm ha1 haN hu hv hw (z := 1) (by simp)).of_norm.congr fun t ↦ ?_
    rw [sumInterpolatedTLog₀_one ha1 haN]
  have hlhs :
      (∑' t : {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1},
        sumInterpolatedT₀ N a r t.1.1 t.1.2.1 t.1.2.2 *
          u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2 - 2)) =
      ∑' p : {p : ℕ × ℕ // p.2 < p.1 ∧ 1 ≤ p.2},
        (∑ idx ∈ admissibleIndexSetDepth p.1.1 p.1.2, interpolatedMultipleTValue N a r idx) *
          u ^ (p.1.1 - p.1.2 - 1) * v ^ (p.1.2 - 1) := by
    let F : {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1} → ℂ := fun t ↦
      sumInterpolatedT₀ N a r t.1.1 t.1.2.1 t.1.2.2 *
        u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2 - 2)
    change ∑' t, F t = _
    rw [← heightFiberEquiv.symm.tsum_eq F]
    have hsum_sig : Summable (fun q ↦ F (heightFiberEquiv.symm q)) :=
      (heightFiberEquiv.symm.summable_iff).mpr hsum_t
    rw [hsum_sig.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
    refine tsum_congr fun p ↦ ?_
    rw [tsum_fintype]
    simp only [F, heightFiberEquiv, Equiv.coe_fn_symm_mk]
    rw [Finset.sum_coe_sort (s := Finset.Icc 1 (min p.1.2 (p.1.1 - p.1.2)))
        (f := fun s ↦ sumInterpolatedT₀ N a r p.1.1 p.1.2 s *
          u ^ (p.1.1 - p.1.2 - s) * v ^ (p.1.2 - s) * w ^ (2 * s - 2)),
      sum_admissibleIndexSetDepth_eq_sum_height, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs' := Finset.mem_Icc.mp hs
    have hmin := le_min_iff.mp hs'.2
    have hp := p.2
    have hw_pow : w ^ (2 * s - 2) = u ^ (s - 1) * v ^ (s - 1) := by
      rw [show 2 * s - 2 = 2 * (s - 1) by omega, pow_mul, hw_sq, mul_pow]
    have hu_exp : u ^ (p.1.1 - p.1.2 - s) * u ^ (s - 1) = u ^ (p.1.1 - p.1.2 - 1) := by
      rw [← pow_add]; congr 1; omega
    have hv_exp : v ^ (p.1.2 - s) * v ^ (s - 1) = v ^ (p.1.2 - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hw_pow, sumInterpolatedT₀_def]
    calc (∑ idx ∈ admissibleIndexSet p.1.1 p.1.2 s, interpolatedMultipleTValue N a r idx) *
            u ^ (p.1.1 - p.1.2 - s) * v ^ (p.1.2 - s) * (u ^ (s - 1) * v ^ (s - 1))
        = (∑ idx ∈ admissibleIndexSet p.1.1 p.1.2 s, interpolatedMultipleTValue N a r idx) *
            (u ^ (p.1.1 - p.1.2 - s) * u ^ (s - 1)) *
            (v ^ (p.1.2 - s) * v ^ (s - 1)) := by ring
      _ = (∑ idx ∈ admissibleIndexSet p.1.1 p.1.2 s, interpolatedMultipleTValue N a r idx) *
            u ^ (p.1.1 - p.1.2 - 1) * v ^ (p.1.2 - 1) := by rw [hu_exp, hv_exp]
  rw [← hlhs, hthm]
  have hpref : (((a : ℂ) - (u + v * r)) * ((a : ℂ) - 0)) = (a : ℂ) * ((a : ℂ) - u - v * r) := by
    ring
  have ha1_eq : ((a : ℂ) + (-u + v * (1 - r))) / (N : ℂ) =
      ((a : ℂ) - u + v * (1 - r)) / (N : ℂ) := by ring
  have ha2_eq : ((a : ℂ) + 0) / (N : ℂ) = (a : ℂ) / (N : ℂ) := by ring
  have hb1_eq : ((a : ℂ) - (u + v * r)) / (N : ℂ) + 1 =
      ((a : ℂ) - u - v * r) / (N : ℂ) + 1 := by ring
  have hb2_eq : ((a : ℂ) - 0) / (N : ℂ) + 1 = (a : ℂ) / (N : ℂ) + 1 := by ring
  rw [hpref, ha1_eq, ha2_eq, hb1_eq, hb2_eq]

private lemma tsum_weighted_zero_zero (N a : ℕ) (r : ℂ) :
    (∑' p : {p : ℕ × ℕ // p.2 < p.1 ∧ 1 ≤ p.2},
      (∑ idx ∈ admissibleIndexSetDepth p.1.1 p.1.2, interpolatedMultipleTValue N a r idx) *
        (0 : ℂ) ^ (p.1.1 - p.1.2 - 1) * (0 : ℂ) ^ (p.1.2 - 1)) =
      (multipleTValue N a [2] : ℂ) := by
  let p₀ : {p : ℕ × ℕ // p.2 < p.1 ∧ 1 ≤ p.2} := ⟨(2, 1), by norm_num, le_rfl⟩
  rw [tsum_eq_single p₀]
  · simp [p₀, admissibleIndexSetDepth_two_one]
  · intro p hp
    have hne : p.1.1 - p.1.2 - 1 ≠ 0 ∨ p.1.2 - 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hp
      apply Subtype.ext
      rcases p with ⟨⟨k, n⟩, hlt, hn⟩
      dsimp only [p₀] at h hlt hn ⊢
      ext <;> dsimp <;> omega
    rcases hne with h1 | h2
    · rw [zero_pow h1, mul_zero, zero_mul]
    · rw [zero_pow h2, mul_zero]

/-- Counterexample witnessing that replacing $t_{N,a}^r$ by $t_{2a,a}^r$ on the left-hand side of
the general-$N$ specialization fails at $(N, a, r, u, v) = (1, 1, 0, 0, 0)$ since
$t(2) = \pi^2 / 8 \ne \pi^2 / 6 = \zeta(2)$. -/
theorem counterexample_main_tex_372 :
    (∑' p : {p : ℕ × ℕ // p.2 < p.1 ∧ 1 ≤ p.2},
      (∑ idx ∈ admissibleIndexSetDepth p.1.1 p.1.2,
        interpolatedMultipleTValue 2 1 (0 : ℂ) idx) *
        (0 : ℂ) ^ (p.1.1 - p.1.2 - 1) * (0 : ℂ) ^ (p.1.2 - 1)) ≠
    1 / ((1 : ℂ) * ((1 : ℂ) - 0 - 0 * 0)) *
      Hypergeometric.generalized
        ![((1 : ℂ) - 0 + 0 * (1 - 0)) / (1 : ℂ), (1 : ℂ) / (1 : ℂ), (1 : ℂ)]
        ![((1 : ℂ) - 0 - 0 * 0) / (1 : ℂ) + 1, (1 : ℂ) / (1 : ℂ) + 1] 1 := by
  have hrhs := (weighted_sum_uv_eq_w_sq (N := 1) (a := 1) (r := 0) (u := 0) (v := 0)
    le_rfl le_rfl (by simpa using genRadius_pos (0 : ℂ))
    (by simpa using genRadius_pos (0 : ℂ))
    (by simpa using sq_pos_of_pos (genRadius_pos (0 : ℂ)))).symm
  simp only [Nat.cast_one] at hrhs
  rw [hrhs, tsum_weighted_zero_zero, tsum_weighted_zero_zero]
  intro heq
  have hreal : multipleTValue 2 1 [2] = multipleTValue 1 1 [2] := Complex.ofReal_injective heq
  rw [← classicalMultipleT_def, classicalMultipleT_two, multipleTValue_one_one] at hreal
  have hzeta : (MultipleZeta.multipleZeta [2] : ℂ) = (Real.pi : ℂ) ^ 2 / 6 := by
    rw [MultipleZeta.multipleZeta_singleton_eq_riemannZeta le_rfl]
    simpa only [Nat.cast_ofNat] using riemannZeta_two
  have hzeta_real : MultipleZeta.multipleZeta [2] = Real.pi ^ 2 / 6 :=
    Complex.ofReal_injective (by simpa [Complex.ofReal_div, Complex.ofReal_pow] using hzeta)
  rw [hzeta_real] at hreal
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  linarith

/-! ### 3. Corollary 3.3: Weighted Sum Generating Function at Level $N = 2a$ -/

private lemma scaled_params_lt_genRadius {r u : ℂ}
    (hu : ‖u‖ < genRadius r / (2 * (1 + ‖1 - 2 * r‖))) :
    ‖(1 - 2 * r) * u‖ < genRadius r ∧ ‖(2 : ℂ) * u‖ < genRadius r ∧
      ‖(1 - 2 * r) * u * ((2 : ℂ) * u)‖ < (genRadius r) ^ 2 := by
  have hden_pos : 0 < 1 + ‖1 - 2 * r‖ := by linarith [norm_nonneg (1 - 2 * r)]
  have hgen_pos : 0 < genRadius r := genRadius_pos r
  have hu' : ‖(1 - 2 * r) * u‖ < genRadius r := by
    rw [norm_mul]
    calc ‖1 - 2 * r‖ * ‖u‖
        ≤ (1 + ‖1 - 2 * r‖) * ‖u‖ := by gcongr; linarith
      _ < (1 + ‖1 - 2 * r‖) * (genRadius r / (2 * (1 + ‖1 - 2 * r‖))) := by gcongr
      _ = genRadius r / 2 := by field_simp [hden_pos.ne']
      _ < genRadius r := by linarith
  have hv' : ‖(2 : ℂ) * u‖ < genRadius r := by
    rw [norm_mul, Complex.norm_ofNat]
    calc (2 : ℝ) * ‖u‖
        < 2 * (genRadius r / (2 * (1 + ‖1 - 2 * r‖))) := by gcongr
      _ = genRadius r / (1 + ‖1 - 2 * r‖) := by field_simp [hden_pos.ne']
      _ ≤ genRadius r := div_le_self hgen_pos.le (by linarith [norm_nonneg (1 - 2 * r)])
  have huv' : ‖(1 - 2 * r) * u * ((2 : ℂ) * u)‖ < (genRadius r) ^ 2 := by
    rw [norm_mul, sq]
    exact mul_lt_mul'' hu' hv' (norm_nonneg _) (norm_nonneg _)
  exact ⟨hu', hv', huv'⟩

/-- Weighted sum generating function at level $N = 2a$:
$$\sum_{k > n \ge 1} \left((1 - 2r)^{k-n-1} 2^{n-1}
    \sum_{\mathbf{k} \in I_0(k, n)} t_{2a,a}^r(\mathbf{k})\right) u^{k-2}
  = a^{-2} 2^{2u/a} t(2)
    \exp\left(\sum_{m=0}^\infty \frac{4(2^{m+1} - 1) t(m + 2)}
      {(m + 2) a^{m+2} (2^{m+2} - 1)} u^{m+2}\right).$$ -/
theorem corollary_3_3 {a : ℕ} (ha : 1 ≤ a) {r u : ℂ}
    (hu : ‖u‖ < min (genRadius r / (2 * (1 + ‖1 - 2 * r‖))) ((a : ℝ) / 2)) :
    (∑' p : {p : ℕ × ℕ // p.2 < p.1 ∧ 1 ≤ p.2},
      ((1 - 2 * r) ^ (p.1.1 - p.1.2 - 1) * (2 : ℂ) ^ (p.1.2 - 1) *
        ∑ idx ∈ admissibleIndexSetDepth p.1.1 p.1.2,
          interpolatedMultipleTValue (2 * a) a r idx) * u ^ (p.1.1 - 2)) =
      ((a : ℂ) ^ 2)⁻¹ * (2 : ℂ) ^ (2 * u / (a : ℂ)) * (classicalMultipleT [2] : ℂ) *
        Complex.exp (∑' m : ℕ,
          (4 * ((2 : ℂ) ^ (m + 1) - 1) * (classicalMultipleT [m + 2] : ℂ)) /
            (((m + 2 : ℕ) : ℂ) * (a : ℂ) ^ (m + 2) * ((2 : ℂ) ^ (m + 2) - 1)) * u ^ (m + 2)) := by
  have hu1 : ‖u‖ < genRadius r / (2 * (1 + ‖1 - 2 * r‖)) := lt_of_lt_of_le hu (min_le_left _ _)
  have hu2 : ‖u‖ < (a : ℝ) / 2 := lt_of_lt_of_le hu (min_le_right _ _)
  rcases scaled_params_lt_genRadius hu1 with ⟨hu', hv', huv'⟩
  have hspec := weighted_sum_uv_eq_w_sq (N := 2 * a) (a := a) ha (by omega) hu' hv' huv'
  have hlhs_eq :
      (∑' p : {p : ℕ × ℕ // p.2 < p.1 ∧ 1 ≤ p.2},
        ((1 - 2 * r) ^ (p.1.1 - p.1.2 - 1) * (2 : ℂ) ^ (p.1.2 - 1) *
          ∑ idx ∈ admissibleIndexSetDepth p.1.1 p.1.2,
            interpolatedMultipleTValue (2 * a) a r idx) * u ^ (p.1.1 - 2)) =
      (∑' p : {p : ℕ × ℕ // p.2 < p.1 ∧ 1 ≤ p.2},
        (∑ idx ∈ admissibleIndexSetDepth p.1.1 p.1.2,
            interpolatedMultipleTValue (2 * a) a r idx) *
          ((1 - 2 * r) * u) ^ (p.1.1 - p.1.2 - 1) * ((2 : ℂ) * u) ^ (p.1.2 - 1)) := by
    refine tsum_congr fun p ↦ ?_
    have hp := p.2
    rw [mul_pow, mul_pow]
    have hexp : u ^ (p.1.1 - p.1.2 - 1) * u ^ (p.1.2 - 1) = u ^ (p.1.1 - 2) := by
      rw [← pow_add]; congr 1; omega
    calc ((1 - 2 * r) ^ (p.1.1 - p.1.2 - 1) * (2 : ℂ) ^ (p.1.2 - 1) *
            ∑ idx ∈ admissibleIndexSetDepth p.1.1 p.1.2,
              interpolatedMultipleTValue (2 * a) a r idx) * u ^ (p.1.1 - 2)
        = (∑ idx ∈ admissibleIndexSetDepth p.1.1 p.1.2,
              interpolatedMultipleTValue (2 * a) a r idx) *
            (1 - 2 * r) ^ (p.1.1 - p.1.2 - 1) * (2 : ℂ) ^ (p.1.2 - 1) *
            (u ^ (p.1.1 - p.1.2 - 1) * u ^ (p.1.2 - 1)) := by rw [hexp]; ring
      _ = _ := by ring
  rw [hlhs_eq, hspec]
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_ne : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hau_ne : (a : ℂ) - u ≠ 0 := by
    intro h0
    have hnorm : ‖u‖ = (a : ℝ) := by
      rw [show u = (a : ℂ) by linear_combination -h0, Complex.norm_natCast]
    linarith
  set z : ℂ := u / (a : ℂ)
  set C : ℂ := 1 / 2 + z / 2
  have hz_lt_half : ‖z‖ < 1 / 2 := by
    rw [norm_div, Complex.norm_natCast, div_lt_iff₀ ha_pos]
    linarith
  have hz_lt_one : ‖z‖ < 1 := by linarith
  have hC_re_bounds : 1 / 4 < C.re ∧ C.re < 3 / 4 := by
    have hre : C.re = 1 / 2 + z.re / 2 := by simp [C]
    have habs : |z.re| < 1 / 2 := (Complex.abs_re_le_norm z).trans_lt hz_lt_half
    have hlo : -(1 / 2 : ℝ) < z.re := (abs_lt.mp habs).1
    have hhi : z.re < 1 / 2 := (abs_lt.mp habs).2
    rw [hre]; exact ⟨by linarith, by linarith⟩
  have hC_re : C.re < 1 := by linarith
  have hC_int : ∀ n : ℤ, C ≠ n := fun n hn ↦ by
    have hre := congrArg Complex.re hn
    simp only [Complex.intCast_re] at hre
    have hgt0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hlt1 : (n : ℝ) < 1 := by linarith
    have h0 : (0 : ℤ) < n := by exact_mod_cast hgt0
    have h1 : n < (1 : ℤ) := by exact_mod_cast hlt1
    omega
  have hp1 : ((a : ℂ) - (1 - 2 * r) * u + (2 : ℂ) * u * (1 - r)) / ((2 * a : ℕ) : ℂ) = C := by
    simp only [C, z]; push_cast; field_simp [ha_ne]; ring
  have hp2 : (a : ℂ) / ((2 * a : ℕ) : ℂ) = 1 / 2 := by
    push_cast; field_simp [ha_ne]
  have hpref : (a : ℂ) - (1 - 2 * r) * u - (2 : ℂ) * u * r = (a : ℂ) - u := by ring
  have hp3 : ((a : ℂ) - u) / ((2 * a : ℕ) : ℂ) + 1 = 2 - C := by
    simp only [C, z]; push_cast; field_simp [ha_ne]; ring
  have hp4 : (1 / 2 : ℂ) + 1 = 3 / 2 := by norm_num
  rw [hpref, hp1, hp2, hp3, hp4, hypergeometric_3F2_one_dixon_one_half hC_re hC_int]
  have hG32 : Complex.Gamma (3 / 2 : ℂ) = (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    rw [show (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 by norm_num,
      Complex.Gamma_add_one _ (by norm_num), Complex.Gamma_one_half_eq]
  have h1C_ne : (1 : ℂ) - C ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [sub_re, one_re, zero_re] at hre; linarith
  have h1C_eq : 1 - C = 1 / 2 - z / 2 := by simp only [C]; ring
  have h32C_eq : 3 / 2 - C = 1 - z / 2 := by simp only [C]; ring
  have h1C_au : 1 - C = ((a : ℂ) - u) / (2 * (a : ℂ)) := by
    simp only [C, z]; field_simp [ha_ne]; ring
  have hG2C : Complex.Gamma (2 - C) =
      ((a : ℂ) - u) / (2 * (a : ℂ)) * Complex.Gamma (1 / 2 - z / 2) := by
    rw [show (2 : ℂ) - C = (1 - C) + 1 by ring, Complex.Gamma_add_one _ h1C_ne]
    exact congrArg₂ (· * ·) h1C_au (congrArg Complex.Gamma h1C_eq)
  have hpi_sq : (Real.pi : ℂ) ^ (1 / 2 : ℂ) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) = (Real.pi : ℂ) := by
    rw [show (Real.pi : ℂ) ^ (1 / 2 : ℂ) = ((√Real.pi : ℝ) : ℂ) by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; norm_num,
      ← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hgamma_step :
      1 / ((a : ℂ) * ((a : ℂ) - u)) *
          ((Real.pi : ℂ) ^ (1 / 2 : ℂ) / 2 *
            (Complex.Gamma (3 / 2 : ℂ) * Complex.Gamma (2 - C) * Complex.Gamma (1 - C) /
              Complex.Gamma (3 / 2 - C) ^ 2)) =
        ((a : ℂ) ^ 2)⁻¹ *
          ((Real.pi : ℂ) / 8 *
            (Complex.Gamma (1 / 2 - z / 2) / Complex.Gamma (1 - z / 2)) ^ 2) := by
    rw [hG32, hG2C, h1C_eq, h32C_eq]
    have hpi_factor :
        (Real.pi : ℂ) ^ (1 / 2 : ℂ) / 2 *
          ((1 / 2 : ℂ) * (Real.pi : ℂ) ^ (1 / 2 : ℂ)) = (Real.pi : ℂ) / 4 := by
      linear_combination (1 / 4 : ℂ) * hpi_sq
    calc 1 / ((a : ℂ) * ((a : ℂ) - u)) *
            ((Real.pi : ℂ) ^ (1 / 2 : ℂ) / 2 *
              ((1 / 2 : ℂ) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) *
                (((a : ℂ) - u) / (2 * (a : ℂ)) * Complex.Gamma (1 / 2 - z / 2)) *
                Complex.Gamma (1 / 2 - z / 2) / Complex.Gamma (1 - z / 2) ^ 2))
        = 1 / ((a : ℂ) * ((a : ℂ) - u)) *
            (((Real.pi : ℂ) ^ (1 / 2 : ℂ) / 2 * ((1 / 2 : ℂ) * (Real.pi : ℂ) ^ (1 / 2 : ℂ))) *
              (((a : ℂ) - u) / (2 * (a : ℂ))) *
              (Complex.Gamma (1 / 2 - z / 2) / Complex.Gamma (1 - z / 2)) ^ 2) := by
            rw [div_pow]; ring
      _ = 1 / ((a : ℂ) * ((a : ℂ) - u)) *
            ((Real.pi : ℂ) / 4 * (((a : ℂ) - u) / (2 * (a : ℂ))) *
              (Complex.Gamma (1 / 2 - z / 2) / Complex.Gamma (1 - z / 2)) ^ 2) := by
            rw [hpi_factor]
      _ = ((a : ℂ) ^ 2)⁻¹ *
            ((Real.pi : ℂ) / 8 *
              (Complex.Gamma (1 / 2 - z / 2) / Complex.Gamma (1 - z / 2)) ^ 2) := by
            field_simp [ha_ne, hau_ne]; ring
  rw [hgamma_step, pi_div_eight_mul_gamma_ratio_sq_eq hz_lt_one]
  have h2z : 2 * z = 2 * u / (a : ℂ) := by simp only [z]; ring
  have htsum_eq :
      (∑' m : ℕ,
        (4 * ((2 : ℂ) ^ (m + 1) - 1) * (classicalMultipleT [m + 2] : ℂ)) /
          (((m + 2 : ℕ) : ℂ) * ((2 : ℂ) ^ (m + 2) - 1)) * z ^ (m + 2)) =
      ∑' m : ℕ,
        (4 * ((2 : ℂ) ^ (m + 1) - 1) * (classicalMultipleT [m + 2] : ℂ)) /
          (((m + 2 : ℕ) : ℂ) * (a : ℂ) ^ (m + 2) * ((2 : ℂ) ^ (m + 2) - 1)) * u ^ (m + 2) := by
    refine tsum_congr fun m ↦ ?_
    simp only [z, div_pow]; field_simp [ha_ne]
  rw [h2z, htsum_eq]; ring

/-! ### 4. Tuple Combinatorics and Power-Series Coefficient Extraction (Corollary 3.4) -/

private def geTwoCompositionsLen (m s : ℕ) : Finset (List ℕ) :=
  (positiveCompositions m s).filter fun l ↦ ∀ c ∈ l, 2 ≤ c

private lemma mem_geTwoCompositionsLen {m s : ℕ} {l : List ℕ} :
    l ∈ geTwoCompositionsLen m s ↔ (∀ c ∈ l, 2 ≤ c) ∧ l.sum = s ∧ l.length = m := by
  simp only [geTwoCompositionsLen, mem_filter, mem_positiveCompositions, isIndex_iff,
    indexWeight_def, indexDepth_def]
  constructor
  · rintro ⟨⟨_, hsum, hlen⟩, hl2⟩; exact ⟨hl2, hsum, hlen⟩
  · rintro ⟨hl2, hsum, hlen⟩
    exact ⟨⟨fun c hc ↦ le_trans (by norm_num) (hl2 c hc), hsum, hlen⟩, hl2⟩

private lemma geTwoCompositionsLen_zero (s : ℕ) :
    geTwoCompositionsLen 0 s = if s = 0 then {[]} else ∅ := by
  ext l
  simp only [mem_geTwoCompositionsLen]
  split_ifs with hs
  · subst hs
    simp only [mem_singleton]
    constructor
    · rintro ⟨_, _, hlen⟩; exact List.eq_nil_of_length_eq_zero hlen
    · rintro rfl; simp
  · simp only [notMem_empty, iff_false, not_and]
    intro _ hsum hlen
    have hl : l = [] := List.eq_nil_of_length_eq_zero hlen
    subst hl; simp at hsum; exact hs hsum.symm

private lemma geTwoCompositionsLen_succ (m s : ℕ) :
    geTwoCompositionsLen (m + 1) s =
      (Finset.Icc 2 s).biUnion fun c ↦ (geTwoCompositionsLen m (s - c)).image (c :: ·) := by
  ext l
  simp only [mem_geTwoCompositionsLen, mem_biUnion, mem_Icc, mem_image]
  constructor
  · rintro ⟨hl2, hsum, hlen⟩
    cases l with
    | nil => simp at hlen
    | cons c t =>
      simp only [List.sum_cons, List.length_cons] at hsum hlen
      have hc2 : 2 ≤ c := hl2 c (by simp)
      have ht2 : ∀ x ∈ t, 2 ≤ x := fun x hx ↦ hl2 x (by simp [hx])
      exact ⟨c, ⟨hc2, by omega⟩, t, ⟨ht2, by omega, by omega⟩, rfl⟩
  · rintro ⟨c, ⟨hc2, hcs⟩, t, ⟨ht2, hts, htl⟩, rfl⟩
    refine ⟨fun x hx ↦ ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact hc2
      · exact ht2 x hx'
    · simp only [List.sum_cons]; omega
    · simp [htl]

private lemma length_le_sum_of_geTwo {l : List ℕ} (hl : ∀ c ∈ l, 2 ≤ c) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons c t ih =>
    have hc : 2 ≤ c := hl c (by simp)
    have ht : t.length ≤ t.sum := ih fun x hx ↦ hl x (by simp [hx])
    simp only [List.length_cons, List.sum_cons]; omega

private lemma geTwoCompositionsLen_eq_empty_of_gt {m s : ℕ} (h : s < m) :
    geTwoCompositionsLen m s = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro l hl
  rcases mem_geTwoCompositionsLen.mp hl with ⟨hl2, hsum, hlen⟩
  have := length_le_sum_of_geTwo hl2
  omega

/-- The finite set of pairs `(n, l)` with `l` having entries `≥ 2` and `n + l.sum = d`. -/
def weightedSumTuples (d : ℕ) : Finset (ℕ × List ℕ) :=
  (Finset.range (d + 1)).biUnion fun n ↦
    ((Finset.range (d - n + 1)).biUnion fun m ↦
      (positiveCompositions m (d - n)).filter fun l ↦ ∀ c ∈ l, 2 ≤ c).image (n, ·)

/-- Definitional expansion of `weightedSumTuples`. -/
theorem weightedSumTuples_def (d : ℕ) :
    weightedSumTuples d =
      (Finset.range (d + 1)).biUnion fun n ↦
        ((Finset.range (d - n + 1)).biUnion fun m ↦
          (positiveCompositions m (d - n)).filter fun l ↦ ∀ c ∈ l, 2 ≤ c).image (n, ·) := by rfl

/-- Membership characterization for `weightedSumTuples`. -/
@[simp] theorem mem_weightedSumTuples {d : ℕ} {p : ℕ × List ℕ} :
    p ∈ weightedSumTuples d ↔ (∀ c ∈ p.2, 2 ≤ c) ∧ p.1 + p.2.sum = d := by
  rcases p with ⟨n, l⟩
  simp only [weightedSumTuples_def, mem_biUnion, mem_range, mem_image, Prod.mk.injEq]
  change (∃ n' < d + 1, ∃ l', (∃ m < d - n' + 1, l' ∈ geTwoCompositionsLen m (d - n')) ∧
      n' = n ∧ l' = l) ↔ _
  simp only [mem_geTwoCompositionsLen]
  constructor
  · rintro ⟨n', hn', l', ⟨m, _, hl2, hsum, _⟩, rfl, rfl⟩
    exact ⟨hl2, by omega⟩
  · rintro ⟨hl2, hsum⟩
    have hlen := length_le_sum_of_geTwo hl2
    exact ⟨n, by omega, l, ⟨l.length, by omega, hl2, by omega, rfl⟩, rfl, rfl⟩

/-- Explicit evaluation `weightedSumTuples 0 = {(0, [])}`. -/
theorem weightedSumTuples_zero : weightedSumTuples 0 = {(0, [])} := by
  ext ⟨n, l⟩
  simp only [mem_weightedSumTuples, mem_singleton, Prod.mk.injEq]
  rcases l with _ | ⟨c, t⟩
  · simp
  · simp; omega

/-- Explicit evaluation `weightedSumTuples 1 = {(1, [])}`. -/
theorem weightedSumTuples_one : weightedSumTuples 1 = {(1, [])} := by
  ext ⟨n, l⟩
  simp only [mem_weightedSumTuples, mem_singleton, Prod.mk.injEq]
  rcases l with _ | ⟨c, t⟩
  · simp
  · simp; omega

/-- Explicit evaluation `weightedSumTuples 2 = {(2, []), (0, [2])}`. -/
theorem weightedSumTuples_two : weightedSumTuples 2 = {(2, []), (0, [2])} := by
  ext ⟨n, l⟩
  simp only [mem_weightedSumTuples, mem_insert, mem_singleton, Prod.mk.injEq]
  rcases l with _ | ⟨c₁, _ | ⟨c₂, t⟩⟩
  · simp
  · simp; omega
  · simp; omega

private lemma sum_weightedSumTuples {M : Type*} [AddCommMonoid M] (d : ℕ)
    (F : ℕ × List ℕ → M) :
    (∑ p ∈ weightedSumTuples d, F p) =
      ∑ n ∈ Finset.range (d + 1),
        ∑ m ∈ Finset.range (d - n + 1),
          ∑ l ∈ geTwoCompositionsLen m (d - n), F (n, l) := by
  rw [weightedSumTuples_def, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
    change ∑ l ∈ (Finset.range (d - n + 1)).biUnion
      (fun m ↦ geTwoCompositionsLen m (d - n)), F (n, l) = _
    rw [Finset.sum_biUnion]
    intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l h₁ h₂
    have hm₁ := (mem_geTwoCompositionsLen.mp h₁).2.2
    have hm₂ := (mem_geTwoCompositionsLen.mp h₂).2.2
    exact hne (hm₁.symm.trans hm₂)
  · intro n₁ _ n₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p h₁ h₂
    rcases mem_image.mp h₁ with ⟨_, _, rfl⟩
    rcases mem_image.mp h₂ with ⟨_, _, h₂'⟩
    exact hne (Prod.mk.inj h₂').1.symm

private lemma sum_geTwoCompositionsLen_succ {M : Type*} [AddCommMonoid M]
    (m s : ℕ) (F : List ℕ → M) :
    (∑ l ∈ geTwoCompositionsLen (m + 1) s, F l) =
      ∑ c ∈ Finset.Icc 2 s, ∑ t ∈ geTwoCompositionsLen m (s - c), F (c :: t) := by
  rw [geTwoCompositionsLen_succ, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
  · intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l h₁ h₂
    rcases mem_image.mp h₁ with ⟨_, _, rfl⟩
    rcases mem_image.mp h₂ with ⟨_, _, h₂'⟩
    exact hne (List.cons.inj h₂').1.symm

private def geTwoSplitEquiv : ℕ × ℕ ≃ Σ s : ℕ, {c : ℕ // c ∈ Finset.Icc 2 s} where
  toFun p := ⟨p.1 + 2 + p.2, ⟨p.1 + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
  invFun q := (q.2.1 - 2, q.1 - q.2.1)
  left_inv p := by rcases p with ⟨j, t⟩; ext <;> dsimp <;> omega
  right_inv q := by
    rcases q with ⟨s, ⟨c, hc⟩⟩
    have hc' := Finset.mem_Icc.mp hc
    have hs : c - 2 + 2 + (s - c) = s := by omega
    refine Sigma.ext hs ?_
    refine (Subtype.heq_iff_coe_eq ?_).mpr (by dsimp; omega)
    intro x; simp [hs]

private lemma pow_tsum_geTwo_real {f : ℕ → ℝ} (hf0 : ∀ c, 0 ≤ f c)
    (hf : Summable fun j : ℕ ↦ f (j + 2)) (m : ℕ) :
    Summable (fun s : ℕ ↦ ∑ l ∈ geTwoCompositionsLen m s, (l.map f).prod) ∧
    (∑' j : ℕ, f (j + 2)) ^ m =
      ∑' s : ℕ, ∑ l ∈ geTwoCompositionsLen m s, (l.map f).prod := by
  induction m with
  | zero =>
    have hterm : ∀ s : ℕ, (∑ l ∈ geTwoCompositionsLen 0 s, (l.map f).prod) =
        if s = 0 then 1 else 0 := fun s ↦ by
      rw [geTwoCompositionsLen_zero]; split_ifs <;> simp
    simp_rw [hterm]
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun s hs ↦ ?_, ?_⟩
    · simp only [mem_singleton] at hs; simp [hs]
    · rw [pow_zero, tsum_eq_single 0]
      · simp
      · intro s hs; simp [hs]
  | succ m ih =>
    rcases ih with ⟨hsum_m, heq_m⟩
    have hgm_nn : ∀ t : ℕ, 0 ≤ ∑ l ∈ geTwoCompositionsLen m t, (l.map f).prod := fun t ↦
      Finset.sum_nonneg fun l _ ↦ List.prod_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨c, _, rfl⟩; exact hf0 c
    have hprod_sum : Summable (fun p : ℕ × ℕ ↦
        f (p.1 + 2) * ∑ l ∈ geTwoCompositionsLen m p.2, (l.map f).prod) :=
      summable_mul_of_summable_norm
        (hf.congr fun j ↦ (Real.norm_of_nonneg (hf0 _)).symm)
        (hsum_m.congr fun t ↦ (Real.norm_of_nonneg (hgm_nn t)).symm)
    have hsig_sum : Summable (fun q : Σ s : ℕ, {c : ℕ // c ∈ Finset.Icc 2 s} ↦
        f ((geTwoSplitEquiv.symm q).1 + 2) *
          ∑ l ∈ geTwoCompositionsLen m (geTwoSplitEquiv.symm q).2, (l.map f).prod) :=
      (geTwoSplitEquiv.symm.summable_iff).mpr hprod_sum
    have hfiber : ∀ s : ℕ,
        (∑' c : {c : ℕ // c ∈ Finset.Icc 2 s},
          f ((geTwoSplitEquiv.symm ⟨s, c⟩).1 + 2) *
            ∑ l ∈ geTwoCompositionsLen m (geTwoSplitEquiv.symm ⟨s, c⟩).2, (l.map f).prod) =
          ∑ l ∈ geTwoCompositionsLen (m + 1) s, (l.map f).prod := fun s ↦ by
      rw [tsum_fintype]
      simp only [geTwoSplitEquiv, Equiv.coe_fn_symm_mk]
      rw [Finset.sum_coe_sort (s := Finset.Icc 2 s)
          (f := fun c ↦ f (c - 2 + 2) * ∑ l ∈ geTwoCompositionsLen m (s - c), (l.map f).prod),
        sum_geTwoCompositionsLen_succ]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hc' := Finset.mem_Icc.mp hc
      rw [Nat.sub_add_cancel hc'.1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ by simp
    have hsum_succ : Summable (fun s : ℕ ↦
        ∑ l ∈ geTwoCompositionsLen (m + 1) s, (l.map f).prod) := by
      have h2 := ((summable_sigma_of_nonneg (fun _ ↦
        mul_nonneg (hf0 _) (hgm_nn _))).mp hsig_sum).2
      exact h2.congr hfiber
    refine ⟨hsum_succ, ?_⟩
    rw [pow_succ', heq_m, tsum_mul_tsum_of_summable_norm
      (hf.congr fun j ↦ (Real.norm_of_nonneg (hf0 _)).symm)
      (hsum_m.congr fun t ↦ (Real.norm_of_nonneg (hgm_nn t)).symm),
      ← geTwoSplitEquiv.symm.tsum_eq, hsig_sum.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
    exact tsum_congr hfiber

private lemma norm_list_map_prod (l : List ℕ) (f : ℕ → ℂ) :
    ‖(l.map f).prod‖ = (l.map fun c ↦ ‖f c‖).prod := by
  induction l with
  | nil => simp
  | cons c t ih => simp [ih]

private lemma pow_tsum_geTwo_complex {f : ℕ → ℂ} (hf : Summable fun j : ℕ ↦ ‖f (j + 2)‖) (m : ℕ) :
    Summable (fun s : ℕ ↦ ‖∑ l ∈ geTwoCompositionsLen m s, (l.map f).prod‖) ∧
    (∑' j : ℕ, f (j + 2)) ^ m =
      ∑' s : ℕ, ∑ l ∈ geTwoCompositionsLen m s, (l.map f).prod := by
  have hreal := pow_tsum_geTwo_real (f := fun c ↦ ‖f c‖) (fun _ ↦ norm_nonneg _) hf m
  have hle : ∀ s : ℕ,
      ‖∑ l ∈ geTwoCompositionsLen m s, (l.map f).prod‖ ≤
        ∑ l ∈ geTwoCompositionsLen m s, (l.map fun c ↦ ‖f c‖).prod := fun s ↦
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun l _ ↦ norm_list_map_prod l f)
  have hsum_norm : Summable (fun s : ℕ ↦ ‖∑ l ∈ geTwoCompositionsLen m s, (l.map f).prod‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hreal.1
  refine ⟨hsum_norm, ?_⟩
  induction m with
  | zero =>
    have hterm : ∀ s : ℕ, (∑ l ∈ geTwoCompositionsLen 0 s, (l.map f).prod) =
        if s = 0 then 1 else 0 := fun s ↦ by
      rw [geTwoCompositionsLen_zero]; split_ifs <;> simp
    simp_rw [hterm]
    rw [pow_zero, tsum_eq_single 0]
    · simp
    · intro s hs; simp [hs]
  | succ m ih =>
    have hreal_m := pow_tsum_geTwo_real (f := fun c ↦ ‖f c‖) (fun _ ↦ norm_nonneg _) hf m
    have hsum_m : Summable (fun s : ℕ ↦ ‖∑ l ∈ geTwoCompositionsLen m s, (l.map f).prod‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun s ↦
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun l _ ↦ norm_list_map_prod l f))
        hreal_m.1
    have heq_m := ih hreal_m (fun s ↦
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun l _ ↦ norm_list_map_prod l f)) hsum_m
    have hprod_sum : Summable (fun p : ℕ × ℕ ↦
        f (p.1 + 2) * ∑ l ∈ geTwoCompositionsLen m p.2, (l.map f).prod) :=
      summable_mul_of_summable_norm hf hsum_m
    have hsig_sum : Summable (fun q : Σ s : ℕ, {c : ℕ // c ∈ Finset.Icc 2 s} ↦
        f ((geTwoSplitEquiv.symm q).1 + 2) *
          ∑ l ∈ geTwoCompositionsLen m (geTwoSplitEquiv.symm q).2, (l.map f).prod) :=
      (geTwoSplitEquiv.symm.summable_iff).mpr hprod_sum
    rw [pow_succ', heq_m, tsum_mul_tsum_of_summable_norm hf hsum_m,
      ← geTwoSplitEquiv.symm.tsum_eq, hsig_sum.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
    refine tsum_congr fun s ↦ ?_
    rw [tsum_fintype]
    simp only [geTwoSplitEquiv, Equiv.coe_fn_symm_mk]
    rw [Finset.sum_coe_sort (s := Finset.Icc 2 s)
        (f := fun c ↦ f (c - 2 + 2) * ∑ l ∈ geTwoCompositionsLen m (s - c), (l.map f).prod),
      sum_geTwoCompositionsLen_succ]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hc' := Finset.mem_Icc.mp hc
    rw [Nat.sub_add_cancel hc'.1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ by simp

private lemma list_map_mul_pow_prod (l : List ℕ) (b : ℕ → ℂ) (u : ℂ) :
    (l.map fun c ↦ b c * u ^ c).prod = (l.map b).prod * u ^ l.sum := by
  induction l with
  | nil => simp
  | cons c t ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]
    ring

private lemma eq_of_tsum_pow_eq {L R : ℕ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hL : ∀ u : ℂ, ‖u‖ < ρ → Summable fun d : ℕ ↦ ‖L d * u ^ d‖)
    (hR : ∀ u : ℂ, ‖u‖ < ρ → Summable fun d : ℕ ↦ ‖R d * u ^ d‖)
    (heq : ∀ u : ℂ, ‖u‖ < ρ → (∑' d : ℕ, L d * u ^ d) = ∑' d : ℕ, R d * u ^ d) :
    ∀ d : ℕ, L d = R d := by
  let c : ℕ → ℂ := fun d ↦ L d - R d
  have hc_sum : ∀ u : ℂ, ‖u‖ < ρ → Summable fun d : ℕ ↦ ‖c d * u ^ d‖ := fun u hu ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun d ↦ ?_)
      ((hL u hu).add (hR u hu))
    rw [show c d * u ^ d = L d * u ^ d - R d * u ^ d by simp only [c]; ring]
    exact norm_sub_le _ _
  have hc_zero : ∀ u : ℂ, ‖u‖ < ρ → (∑' d : ℕ, c d * u ^ d) = 0 := fun u hu ↦ by
    have hsub := ((hL u hu).of_norm).tsum_sub ((hR u hu).of_norm)
    rw [heq u hu, sub_self] at hsub
    rw [← hsub]
    refine tsum_congr fun d ↦ by simp only [c]; ring
  suffices hall : ∀ d : ℕ, c d = 0 by
    intro d; exact sub_eq_zero.mp (hall d)
  set r₀ : ℝ := ρ / 2
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_lt : r₀ < ρ := by simp only [r₀]; linarith
  have hsum_r₀ : Summable fun d : ℕ ↦ ‖c d‖ * r₀ ^ d := by
    have h := hc_sum (r₀ : ℂ)
      (by rw [Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]; exact hr₀_lt)
    refine h.congr fun d ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
  set M : ℝ := ∑' d : ℕ, ‖c d‖ * r₀ ^ d
  have hM_nn : 0 ≤ M := tsum_nonneg fun _ ↦ by positivity
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_contra hne
    have hcn_pos : 0 < ‖c n‖ := norm_pos_iff.mpr hne
    set t : ℝ := min (r₀ / 2) (‖c n‖ * r₀ ^ (n + 1) / (2 * (M + 1)))
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have ht_lt_r₀ : t < r₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have ht_lt_ρ : t < ρ := ht_lt_r₀.trans hr₀_lt
    have hsum_t : Summable fun d : ℕ ↦ c d * (t : ℂ) ^ d :=
      (hc_sum (t : ℂ)
        (by rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]; exact ht_lt_ρ)).of_norm
    have hsplit := hsum_t.sum_add_tsum_nat_add (n + 1)
    have hpre : (∑ d ∈ Finset.range (n + 1), c d * (t : ℂ) ^ d) = c n * (t : ℂ) ^ n := by
      rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun d hd ↦ by
        rw [Finset.mem_range] at hd; rw [ih d hd, zero_mul]), zero_add]
    have h0 : c n * (t : ℂ) ^ n +
        ∑' k : ℕ, c (k + (n + 1)) * (t : ℂ) ^ (k + (n + 1)) = 0 := by
      rw [← hpre, hsplit]
      exact hc_zero (t : ℂ)
        (by rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]; exact ht_lt_ρ)
    have htn_ne : (t : ℂ) ^ n ≠ 0 := pow_ne_zero n (Complex.ofReal_ne_zero.mpr ht_pos.ne')
    have hfac : (∑' k : ℕ, c (k + (n + 1)) * (t : ℂ) ^ (k + (n + 1))) =
        (t : ℂ) ^ n * ∑' k : ℕ, c (k + (n + 1)) * (t : ℂ) ^ (k + 1) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [show k + (n + 1) = n + (k + 1) by omega, pow_add]; ring
    rw [hfac] at h0
    have hcn_eq : c n = -(∑' k : ℕ, c (k + (n + 1)) * (t : ℂ) ^ (k + 1)) := by
      have h0' : (t : ℂ) ^ n * (c n + ∑' k : ℕ, c (k + (n + 1)) * (t : ℂ) ^ (k + 1)) = 0 := by
        linear_combination h0
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h0').resolve_left htn_ne)
    have htail_le : ∀ k : ℕ,
        ‖c (k + (n + 1)) * (t : ℂ) ^ (k + 1)‖ ≤
          (t / r₀ ^ (n + 1)) * (‖c (k + (n + 1))‖ * r₀ ^ (k + (n + 1))) := fun k ↦ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have htk : t ^ k ≤ r₀ ^ k := pow_le_pow_left₀ ht_pos.le ht_lt_r₀.le k
      have hrn_pos : 0 < r₀ ^ (n + 1) := pow_pos hr₀_pos (n + 1)
      calc ‖c (k + (n + 1))‖ * t ^ (k + 1)
          = ‖c (k + (n + 1))‖ * (t * t ^ k) := by rw [pow_succ']
        _ ≤ ‖c (k + (n + 1))‖ * (t * r₀ ^ k) := by gcongr
        _ = (t / r₀ ^ (n + 1)) * (‖c (k + (n + 1))‖ * r₀ ^ (k + (n + 1))) := by
              rw [pow_add r₀ k (n + 1)]; field_simp [hrn_pos.ne']
    have hsum_shift : Summable fun k : ℕ ↦ ‖c (k + (n + 1))‖ * r₀ ^ (k + (n + 1)) :=
      (summable_nat_add_iff (n + 1)).mpr hsum_r₀
    have hsum_tail_norm : Summable fun k : ℕ ↦ ‖c (k + (n + 1)) * (t : ℂ) ^ (k + 1)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) htail_le
        (hsum_shift.mul_left (t / r₀ ^ (n + 1)))
    have htail_sum_le : (∑' k : ℕ, ‖c (k + (n + 1))‖ * r₀ ^ (k + (n + 1))) ≤ M := by
      have hsplit_r := hsum_r₀.sum_add_tsum_nat_add (n + 1)
      have hpre_nn : 0 ≤ ∑ d ∈ Finset.range (n + 1), ‖c d‖ * r₀ ^ d :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    have hnorm_cn : ‖c n‖ ≤ (t / r₀ ^ (n + 1)) * M := by
      rw [hcn_eq, norm_neg]
      calc ‖∑' k : ℕ, c (k + (n + 1)) * (t : ℂ) ^ (k + 1)‖
          ≤ ∑' k : ℕ, ‖c (k + (n + 1)) * (t : ℂ) ^ (k + 1)‖ :=
            norm_tsum_le_tsum_norm hsum_tail_norm
        _ ≤ ∑' k : ℕ, (t / r₀ ^ (n + 1)) * (‖c (k + (n + 1))‖ * r₀ ^ (k + (n + 1))) :=
            hsum_tail_norm.tsum_le_tsum htail_le (hsum_shift.mul_left (t / r₀ ^ (n + 1)))
        _ = (t / r₀ ^ (n + 1)) * ∑' k : ℕ, ‖c (k + (n + 1))‖ * r₀ ^ (k + (n + 1)) :=
            tsum_mul_left
        _ ≤ (t / r₀ ^ (n + 1)) * M := by gcongr
    have ht_bd : t ≤ ‖c n‖ * r₀ ^ (n + 1) / (2 * (M + 1)) := min_le_right _ _
    have hrn_pos : 0 < r₀ ^ (n + 1) := pow_pos hr₀_pos (n + 1)
    have hstrict : (t / r₀ ^ (n + 1)) * M < ‖c n‖ := by
      calc (t / r₀ ^ (n + 1)) * M
          ≤ ((‖c n‖ * r₀ ^ (n + 1) / (2 * (M + 1))) / r₀ ^ (n + 1)) * M := by gcongr
        _ = ‖c n‖ * (M / (2 * (M + 1))) := by field_simp [hrn_pos.ne']
        _ < ‖c n‖ * 1 := by
            gcongr; rw [div_lt_one (by linarith)]; linarith
        _ = ‖c n‖ := mul_one _
    linarith

private lemma classicalMultipleT_nonneg (k : List ℕ) : 0 ≤ classicalMultipleT k := by
  rw [classicalMultipleT_def]; exact multipleTValue_nonneg 2 1 k

private lemma classicalMultipleT_singleton_le_two {c : ℕ} (hc : 2 ≤ c) :
    classicalMultipleT [c] ≤ classicalMultipleT [2] := by
  rw [classicalMultipleT_def, classicalMultipleT_def,
    multipleTValue_singleton le_rfl (by omega) c,
    multipleTValue_singleton le_rfl (by omega) 2]
  have hsum2 : Summable fun q : ℕ ↦ 1 / (((q * 2 + 1 : ℕ) : ℝ) ^ 2) := by
    have h1 : Summable fun m : ℕ ↦ 1 / ((m + 1 : ℝ) ^ 2) := by
      simpa [one_div] using (summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2))
    have hinj : Function.Injective (fun q : ℕ ↦ 2 * q) := fun x y h ↦ by dsimp at h; omega
    refine (h1.comp_injective hinj).congr fun q ↦ ?_
    have hcast : ((q * 2 + 1 : ℕ) : ℝ) = ((2 * q : ℕ) : ℝ) + 1 := by push_cast; ring
    simp [hcast]
  have hle : ∀ q : ℕ, 1 / (((q * 2 + 1 : ℕ) : ℝ) ^ c) ≤ 1 / (((q * 2 + 1 : ℕ) : ℝ) ^ 2) :=
    fun q ↦ one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q * 2 + 1)) hc)
  exact Summable.tsum_le_tsum hle (hsum2.of_nonneg_of_le (fun _ ↦ by positivity) hle) hsum2

private def degSplitEquiv : {p : ℕ × ℕ // p.2 < p.1 ∧ 1 ≤ p.2} ≃
    Σ d : ℕ, {n : ℕ // n ∈ Finset.Icc 1 (d + 1)} where
  toFun p := ⟨p.1.1 - 2, ⟨p.1.2, Finset.mem_Icc.mpr ⟨p.2.2, by omega⟩⟩⟩
  invFun q := ⟨(q.1 + 2, q.2.1), by
    have hq := Finset.mem_Icc.mp q.2.2; dsimp; exact ⟨by omega, hq.1⟩⟩
  left_inv p := by
    rcases p with ⟨⟨k', n⟩, h1, h2⟩
    exact Subtype.ext (Prod.ext (by dsimp at h1 h2 ⊢; omega) rfl)
  right_inv q := by
    rcases q with ⟨d, ⟨n, hn⟩⟩
    have hd : d + 2 - 2 = d := by omega
    refine Sigma.ext hd ?_
    refine (Subtype.heq_iff_coe_eq ?_).mpr rfl
    intro x; simp [hd]

private def antiSplitEquiv : ℕ × ℕ ≃ Σ d : ℕ, {n : ℕ // n ∈ Finset.range (d + 1)} where
  toFun p := ⟨p.1 + p.2, ⟨p.1, Finset.mem_range.mpr (by omega)⟩⟩
  invFun q := (q.2.1, q.1 - q.2.1)
  left_inv p := by rcases p with ⟨n, s⟩; exact Prod.ext rfl (by dsimp; omega)
  right_inv q := by
    rcases q with ⟨d, ⟨n, hn⟩⟩
    have hn' := Finset.mem_range.mp hn
    have hd : n + (d - n) = d := by omega
    refine Sigma.ext hd ?_
    refine (Subtype.heq_iff_coe_eq ?_).mpr rfl
    intro x; simp [hd]

private lemma lhs_power_series_expansion {a : ℕ} (ha : 1 ≤ a) {r u : ℂ}
    (hu : ‖u‖ < genRadius r / (2 * (1 + ‖1 - 2 * r‖))) :
    let L : ℕ → ℂ := fun d ↦
      ∑ n ∈ Finset.Icc 1 (d + 1),
        (1 - 2 * r) ^ (d + 1 - n) * (2 : ℂ) ^ (n - 1) *
          ∑ idx ∈ admissibleIndexSetDepth (d + 2) n, interpolatedMultipleTValue (2 * a) a r idx
    Summable (fun d : ℕ ↦ ‖L d * u ^ d‖) ∧
    (∑' p : {p : ℕ × ℕ // p.2 < p.1 ∧ 1 ≤ p.2},
      ((1 - 2 * r) ^ (p.1.1 - p.1.2 - 1) * (2 : ℂ) ^ (p.1.2 - 1) *
        ∑ idx ∈ admissibleIndexSetDepth p.1.1 p.1.2,
          interpolatedMultipleTValue (2 * a) a r idx) * u ^ (p.1.1 - 2)) =
      ∑' d : ℕ, L d * u ^ d := by
  intro L
  rcases scaled_params_lt_genRadius hu with ⟨hu', hv', huv'⟩
  have hsum_p_norm : Summable (fun p : {p : ℕ × ℕ // p.2 < p.1 ∧ 1 ≤ p.2} ↦
      ‖((1 - 2 * r) ^ (p.1.1 - p.1.2 - 1) * (2 : ℂ) ^ (p.1.2 - 1) *
        ∑ idx ∈ admissibleIndexSetDepth p.1.1 p.1.2,
          interpolatedMultipleTValue (2 * a) a r idx) * u ^ (p.1.1 - 2)‖) := by
    refine (summable_weighted_sum_uv_norm (N := 2 * a) (a := a) ha (by omega)
      hu' hv' huv').congr fun p ↦ ?_
    congr 1
    have hp := p.2
    rw [mul_pow, mul_pow]
    have hexp : u ^ (p.1.1 - p.1.2 - 1) * u ^ (p.1.2 - 1) = u ^ (p.1.1 - 2) := by
      rw [← pow_add]; congr 1; omega
    calc (∑ idx ∈ admissibleIndexSetDepth p.1.1 p.1.2,
            interpolatedMultipleTValue (2 * a) a r idx) *
          ((1 - 2 * r) ^ (p.1.1 - p.1.2 - 1) * u ^ (p.1.1 - p.1.2 - 1)) *
          ((2 : ℂ) ^ (p.1.2 - 1) * u ^ (p.1.2 - 1))
        = ((1 - 2 * r) ^ (p.1.1 - p.1.2 - 1) * (2 : ℂ) ^ (p.1.2 - 1) *
            ∑ idx ∈ admissibleIndexSetDepth p.1.1 p.1.2,
              interpolatedMultipleTValue (2 * a) a r idx) *
            (u ^ (p.1.1 - p.1.2 - 1) * u ^ (p.1.2 - 1)) := by ring
      _ = _ := by rw [hexp]
  have hsig_norm := (degSplitEquiv.symm.summable_iff).mpr hsum_p_norm
  have hprod := (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mp hsig_norm
  have hL_norm : Summable fun d : ℕ ↦ ‖L d * u ^ d‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun d ↦ ?_) hprod.2
    rw [tsum_fintype]
    simp only [degSplitEquiv, Equiv.coe_fn_symm_mk]
    rw [Finset.sum_coe_sort (s := Finset.Icc 1 (d + 1))
      (f := fun n ↦ ‖((1 - 2 * r) ^ (d + 2 - n - 1) * (2 : ℂ) ^ (n - 1) *
        ∑ idx ∈ admissibleIndexSetDepth (d + 2) n,
          interpolatedMultipleTValue (2 * a) a r idx) * u ^ (d + 2 - 2)‖)]
    simp only [L, Finset.sum_mul]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ ?_)
    congr 1
    have hsub : d + 2 - n - 1 = d + 1 - n := by omega
    have hsub2 : d + 2 - 2 = d := by omega
    rw [hsub, hsub2]
  refine ⟨hL_norm, ?_⟩
  let G : {p : ℕ × ℕ // p.2 < p.1 ∧ 1 ≤ p.2} → ℂ := fun p ↦
    ((1 - 2 * r) ^ (p.1.1 - p.1.2 - 1) * (2 : ℂ) ^ (p.1.2 - 1) *
      ∑ idx ∈ admissibleIndexSetDepth p.1.1 p.1.2,
        interpolatedMultipleTValue (2 * a) a r idx) * u ^ (p.1.1 - 2)
  change ∑' p, G p = _
  have hsig_G : Summable (fun q ↦ G (degSplitEquiv.symm q)) :=
    (degSplitEquiv.symm.summable_iff).mpr hsum_p_norm.of_norm
  rw [← degSplitEquiv.symm.tsum_eq G,
    hsig_G.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
  refine tsum_congr fun d ↦ ?_
  rw [tsum_fintype]
  simp only [G, degSplitEquiv, Equiv.coe_fn_symm_mk]
  rw [Finset.sum_coe_sort (s := Finset.Icc 1 (d + 1))
    (f := fun n ↦ ((1 - 2 * r) ^ (d + 2 - n - 1) * (2 : ℂ) ^ (n - 1) *
      ∑ idx ∈ admissibleIndexSetDepth (d + 2) n,
        interpolatedMultipleTValue (2 * a) a r idx) * u ^ (d + 2 - 2))]
  simp only [L, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hsub : d + 2 - n - 1 = d + 1 - n := by omega
  have hsub2 : d + 2 - 2 = d := by omega
  rw [hsub, hsub2]

private noncomputable def weightedLogCoeff (a c : ℕ) : ℂ :=
  (4 * ((2 : ℂ) ^ (c - 1) - 1) * (classicalMultipleT [c] : ℂ)) /
    ((c : ℂ) * (a : ℂ) ^ c * ((2 : ℂ) ^ c - 1))

private lemma norm_weightedLogCoeff_le {a c : ℕ} (ha : 1 ≤ a) (hc : 2 ≤ c) :
    ‖weightedLogCoeff a c‖ ≤ 4 * classicalMultipleT [2] / (a : ℝ) ^ c := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2c_gt : (1 : ℝ) < (2 : ℝ) ^ c :=
    lt_of_lt_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega : 1 ≤ c))
  have h2cm_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (c - 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have h2sub_le : (2 : ℝ) ^ (c - 1) - 1 ≤ (2 : ℝ) ^ c - 1 :=
    sub_le_sub_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)) 1
  have hnum_norm : ‖(2 : ℂ) ^ (c - 1) - 1‖ = (2 : ℝ) ^ (c - 1) - 1 := by
    have hcast : ((2 : ℂ) ^ (c - 1) - 1) = (((2 : ℝ) ^ (c - 1) - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hden_norm : ‖(2 : ℂ) ^ c - 1‖ = (2 : ℝ) ^ c - 1 := by
    have hcast : ((2 : ℂ) ^ c - 1) = (((2 : ℝ) ^ c - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : 1 ≤ c)
  have ht_nn : 0 ≤ classicalMultipleT [c] := classicalMultipleT_nonneg [c]
  have ht2_nn : 0 ≤ classicalMultipleT [2] := classicalMultipleT_nonneg [2]
  have ht_le : classicalMultipleT [c] ≤ classicalMultipleT [2] :=
    classicalMultipleT_singleton_le_two hc
  have hrat : ((2 : ℝ) ^ (c - 1) - 1) / ((2 : ℝ) ^ c - 1) ≤ 1 :=
    (div_le_one (by linarith)).mpr h2sub_le
  have hrat_nn : 0 ≤ ((2 : ℝ) ^ (c - 1) - 1) / ((2 : ℝ) ^ c - 1) :=
    div_nonneg (by linarith) (by linarith)
  have h1c : 1 / (c : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hc1
  simp only [weightedLogCoeff, norm_div, norm_mul, Complex.norm_ofNat, hnum_norm, Complex.norm_real,
    Real.norm_of_nonneg ht_nn, Complex.norm_natCast, norm_pow, hden_norm]
  calc 4 * ((2 : ℝ) ^ (c - 1) - 1) * classicalMultipleT [c] /
          ((c : ℝ) * (a : ℝ) ^ c * ((2 : ℝ) ^ c - 1))
      = (4 * classicalMultipleT [c] / (a : ℝ) ^ c) *
          (((2 : ℝ) ^ (c - 1) - 1) / ((2 : ℝ) ^ c - 1)) * (1 / (c : ℝ)) := by
            have hne1 : (c : ℝ) ≠ 0 := by positivity
            have hne2 : (a : ℝ) ^ c ≠ 0 := by positivity
            have hne3 : (2 : ℝ) ^ c - 1 ≠ 0 := by linarith
            field_simp [hne1, hne2, hne3]
    _ ≤ (4 * classicalMultipleT [2] / (a : ℝ) ^ c) * 1 * 1 := by
          have h1 : 4 * classicalMultipleT [c] / (a : ℝ) ^ c ≤
              4 * classicalMultipleT [2] / (a : ℝ) ^ c := by gcongr
          have h12 : (4 * classicalMultipleT [c] / (a : ℝ) ^ c) *
              (((2 : ℝ) ^ (c - 1) - 1) / ((2 : ℝ) ^ c - 1)) ≤
              (4 * classicalMultipleT [2] / (a : ℝ) ^ c) * 1 :=
            mul_le_mul h1 hrat hrat_nn (by positivity)
          exact mul_le_mul h12 h1c (by positivity) (by positivity)
    _ = 4 * classicalMultipleT [2] / (a : ℝ) ^ c := by ring

private noncomputable def weightedExpCoeff (a m s : ℕ) : ℂ :=
  ((m.factorial : ℂ)⁻¹) * ∑ l ∈ geTwoCompositionsLen m s, (l.map (weightedLogCoeff a)).prod

private noncomputable def weightedExpSum (a s : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (s + 1), weightedExpCoeff a m s

private noncomputable def weightedRhsCoeff (a d : ℕ) : ℂ :=
  ((a : ℂ) ^ 2)⁻¹ * (classicalMultipleT [2] : ℂ) *
    ∑ n ∈ Finset.range (d + 1),
      ((n.factorial : ℂ)⁻¹ * (2 * (Real.log 2 : ℂ) / (a : ℂ)) ^ n) * weightedExpSum a (d - n)

private lemma exp_tsum_weightedLogCoeff_eq {a : ℕ} (ha : 1 ≤ a) {u : ℂ}
    (hu : ‖u‖ < (a : ℝ) / 2) :
    Summable (fun s : ℕ ↦ ‖weightedExpSum a s * u ^ s‖) ∧
    Complex.exp (∑' m : ℕ,
      (4 * ((2 : ℂ) ^ (m + 1) - 1) * (classicalMultipleT [m + 2] : ℂ)) /
        (((m + 2 : ℕ) : ℂ) * (a : ℂ) ^ (m + 2) * ((2 : ℂ) ^ (m + 2) - 1)) * u ^ (m + 2)) =
      ∑' s : ℕ, weightedExpSum a s * u ^ s := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hua : ‖u‖ / (a : ℝ) < 1 := by rw [div_lt_one ha_pos]; linarith
  have ht2_nn : 0 ≤ classicalMultipleT [2] := classicalMultipleT_nonneg [2]
  have hbu_sum : Summable fun j : ℕ ↦ ‖weightedLogCoeff a (j + 2) * u ^ (j + 2)‖ := by
    have hgeom : Summable fun j : ℕ ↦ (4 * classicalMultipleT [2]) * (‖u‖ / (a : ℝ)) ^ j :=
      (summable_geometric_of_lt_one (by positivity) hua).mul_left (4 * classicalMultipleT [2])
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hgeom
    rw [norm_mul, norm_pow]
    have hpow_le : (‖u‖ / (a : ℝ)) ^ (j + 2) ≤ (‖u‖ / (a : ℝ)) ^ j :=
      pow_le_pow_of_le_one (by positivity) hua.le (by omega)
    calc ‖weightedLogCoeff a (j + 2)‖ * ‖u‖ ^ (j + 2)
        ≤ (4 * classicalMultipleT [2] / (a : ℝ) ^ (j + 2)) * ‖u‖ ^ (j + 2) := by
            gcongr; exact norm_weightedLogCoeff_le ha (by omega)
      _ = (4 * classicalMultipleT [2]) * (‖u‖ / (a : ℝ)) ^ (j + 2) := by rw [div_pow]; ring
      _ ≤ (4 * classicalMultipleT [2]) * (‖u‖ / (a : ℝ)) ^ j := by gcongr
  set B : ℝ := ∑' j : ℕ, ‖weightedLogCoeff a (j + 2) * u ^ (j + 2)‖
  have hterm_pow : ∀ m s : ℕ,
      (∑ l ∈ geTwoCompositionsLen m s, (l.map fun c ↦ weightedLogCoeff a c * u ^ c).prod) =
        (∑ l ∈ geTwoCompositionsLen m s, (l.map (weightedLogCoeff a)).prod) * u ^ s := fun m s ↦ by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l hl ↦ by
      rw [list_map_mul_pow_prod, (mem_geTwoCompositionsLen.mp hl).2.1]
  have hnorm_double : Summable (fun p : ℕ × ℕ ↦ ‖weightedExpCoeff a p.1 p.2 * u ^ p.2‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    have hreal_m := fun m ↦ pow_tsum_geTwo_real
      (f := fun c ↦ ‖weightedLogCoeff a c * u ^ c‖) (fun _ ↦ norm_nonneg _) hbu_sum m
    have hrow_le : ∀ m s : ℕ,
        ‖weightedExpCoeff a m s * u ^ s‖ ≤
          ((m.factorial : ℝ)⁻¹) *
            ∑ l ∈ geTwoCompositionsLen m s,
              (l.map fun c ↦ ‖weightedLogCoeff a c * u ^ c‖).prod := fun m s ↦ by
      rw [weightedExpCoeff, mul_assoc, ← hterm_pow m s, norm_mul, norm_inv, Complex.norm_natCast]
      gcongr
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun l _ ↦ norm_list_map_prod l _)
    refine ⟨fun m ↦ Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hrow_le m)
      ((hreal_m m).1.mul_left ((m.factorial : ℝ)⁻¹)), ?_⟩
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (Real.summable_pow_div_factorial B)
    calc (∑' s : ℕ, ‖weightedExpCoeff a m s * u ^ s‖)
        ≤ ∑' s : ℕ, ((m.factorial : ℝ)⁻¹) *
            ∑ l ∈ geTwoCompositionsLen m s,
              (l.map fun c ↦ ‖weightedLogCoeff a c * u ^ c‖).prod :=
          Summable.tsum_le_tsum (hrow_le m)
            (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hrow_le m)
              ((hreal_m m).1.mul_left ((m.factorial : ℝ)⁻¹)))
            ((hreal_m m).1.mul_left ((m.factorial : ℝ)⁻¹))
      _ = ((m.factorial : ℝ)⁻¹) * ∑' s : ℕ,
            ∑ l ∈ geTwoCompositionsLen m s,
              (l.map fun c ↦ ‖weightedLogCoeff a c * u ^ c‖).prod := tsum_mul_left
      _ = B ^ m / (m.factorial : ℝ) := by rw [← (hreal_m m).2, div_eq_inv_mul]
  have hE_sum : Summable fun s : ℕ ↦ ‖weightedExpSum a s * u ^ s‖ := by
    have hswap : Summable (fun p : ℕ × ℕ ↦ ‖weightedExpCoeff a p.2 p.1 * u ^ p.1‖) :=
      (hnorm_double.comp_injective Prod.swap_injective).congr fun p ↦ by
        simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
    have hcol := ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hswap).2
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) hcol
    have htsum_eq : (∑' m : ℕ, ‖weightedExpCoeff a m s * u ^ s‖) =
        ∑ m ∈ Finset.range (s + 1), ‖weightedExpCoeff a m s * u ^ s‖ := by
      rw [tsum_eq_sum (s := Finset.range (s + 1))]
      intro m hm; rw [Finset.mem_range, not_lt] at hm
      simp [weightedExpCoeff, geTwoCompositionsLen_eq_empty_of_gt (by omega : s < m)]
    rw [htsum_eq, weightedExpSum, Finset.sum_mul]
    exact norm_sum_le _ _
  refine ⟨hE_sum, ?_⟩
  have harg :
      (∑' m : ℕ,
        (4 * ((2 : ℂ) ^ (m + 1) - 1) * (classicalMultipleT [m + 2] : ℂ)) /
          (((m + 2 : ℕ) : ℂ) * (a : ℂ) ^ (m + 2) * ((2 : ℂ) ^ (m + 2) - 1)) * u ^ (m + 2)) =
      ∑' j : ℕ, weightedLogCoeff a (j + 2) * u ^ (j + 2) :=
    tsum_congr fun j ↦ by simp only [weightedLogCoeff]; rfl
  rw [harg, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  dsimp only
  have hstep1 :
      (∑' m : ℕ, (∑' j : ℕ, weightedLogCoeff a (j + 2) * u ^ (j + 2)) ^ m / (m.factorial : ℂ)) =
        ∑' m : ℕ, ∑' s : ℕ, weightedExpCoeff a m s * u ^ s := by
    refine tsum_congr fun m ↦ ?_
    rw [(pow_tsum_geTwo_complex (f := fun c ↦ weightedLogCoeff a c * u ^ c) hbu_sum m).2,
      div_eq_inv_mul, ← tsum_mul_left]
    exact tsum_congr fun s ↦ by simp only [weightedExpCoeff, hterm_pow m s, mul_assoc]
  rw [hstep1, ← Summable.tsum_comm (f := fun m s ↦ weightedExpCoeff a m s * u ^ s)
    hnorm_double.of_norm]
  refine tsum_congr fun s ↦ ?_
  rw [tsum_eq_sum (s := Finset.range (s + 1))]
  · rw [weightedExpSum, Finset.sum_mul]
  · intro m hm; rw [Finset.mem_range, not_lt] at hm
    simp [weightedExpCoeff, geTwoCompositionsLen_eq_empty_of_gt (by omega : s < m)]

private lemma rhs_power_series_expansion {a : ℕ} (ha : 1 ≤ a) {u : ℂ} (hu : ‖u‖ < (a : ℝ) / 2) :
    Summable (fun d : ℕ ↦ ‖weightedRhsCoeff a d * u ^ d‖) ∧
    ((a : ℂ) ^ 2)⁻¹ * (2 : ℂ) ^ (2 * u / (a : ℂ)) * (classicalMultipleT [2] : ℂ) *
        Complex.exp (∑' m : ℕ,
          (4 * ((2 : ℂ) ^ (m + 1) - 1) * (classicalMultipleT [m + 2] : ℂ)) /
            (((m + 2 : ℕ) : ℂ) * (a : ℂ) ^ (m + 2) * ((2 : ℂ) ^ (m + 2) - 1)) * u ^ (m + 2)) =
      ∑' d : ℕ, weightedRhsCoeff a d * u ^ d := by
  let α : ℂ := 2 * (Real.log 2 : ℂ) / (a : ℂ)
  let K₀ : ℂ := ((a : ℂ) ^ 2)⁻¹ * (classicalMultipleT [2] : ℂ)
  rcases exp_tsum_weightedLogCoeff_eq ha hu with ⟨hE_sum, hexp_S⟩
  have hexp_α : (2 : ℂ) ^ (2 * u / (a : ℂ)) =
      ∑' n : ℕ, ((n.factorial : ℂ)⁻¹ * α ^ n) * u ^ n := by
    have hlog2 : Complex.log (2 : ℂ) = ((Real.log 2 : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_ofNat] using (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)).symm
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), hlog2,
      show ((Real.log 2 : ℝ) : ℂ) * (2 * u / (a : ℂ)) = α * u by simp only [α]; ring,
      Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    exact tsum_congr fun n ↦ by rw [mul_pow, div_eq_inv_mul]; ring
  have hα_sum : Summable fun n : ℕ ↦ ‖((n.factorial : ℂ)⁻¹ * α ^ n) * u ^ n‖ := by
    refine (Real.summable_pow_div_factorial (‖α‖ * ‖u‖)).congr fun n ↦ ?_
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, norm_pow, mul_pow,
      div_eq_inv_mul, mul_assoc]
  have hprod_norm : Summable (fun p : ℕ × ℕ ↦
      ‖((p.1.factorial : ℂ)⁻¹ * α ^ p.1) * u ^ p.1 * (weightedExpSum a p.2 * u ^ p.2)‖) :=
    (summable_mul_of_summable_norm
      (hα_sum.congr fun n ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)
      (hE_sum.congr fun s ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm)).congr fun p ↦
        (norm_mul _ _).symm
  have hsig_prod_norm : Summable (fun q : Σ d : ℕ, {n : ℕ // n ∈ Finset.range (d + 1)} ↦
      ‖(((antiSplitEquiv.symm q).1.factorial : ℂ)⁻¹ * α ^ (antiSplitEquiv.symm q).1) *
          u ^ (antiSplitEquiv.symm q).1 *
          (weightedExpSum a (antiSplitEquiv.symm q).2 * u ^ (antiSplitEquiv.symm q).2)‖) :=
    (antiSplitEquiv.symm.summable_iff).mpr hprod_norm
  have hR_sum : Summable fun d : ℕ ↦ ‖weightedRhsCoeff a d * u ^ d‖ := by
    have hcol := ((summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mp hsig_prod_norm).2
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun d ↦ ?_) (hcol.mul_left ‖K₀‖)
    rw [tsum_fintype]
    simp only [antiSplitEquiv, Equiv.coe_fn_symm_mk]
    rw [Finset.sum_coe_sort (s := Finset.range (d + 1))
      (f := fun n ↦ ‖((n.factorial : ℂ)⁻¹ * α ^ n) * u ^ n *
        (weightedExpSum a (d - n) * u ^ (d - n))‖)]
    change ‖K₀ * (∑ n ∈ Finset.range (d + 1),
      ((n.factorial : ℂ)⁻¹ * α ^ n) * weightedExpSum a (d - n)) * u ^ d‖ ≤ _
    rw [mul_assoc, norm_mul]
    gcongr
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n hn ↦ ?_)
    have hn' := Finset.mem_range.mp hn
    congr 1
    have hpow : u ^ n * u ^ (d - n) = u ^ d := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    calc (((n.factorial : ℂ)⁻¹ * α ^ n) * weightedExpSum a (d - n)) * u ^ d
        = ((n.factorial : ℂ)⁻¹ * α ^ n) * weightedExpSum a (d - n) * (u ^ n * u ^ (d - n)) := by
            rw [hpow]
      _ = _ := by ring
  refine ⟨hR_sum, ?_⟩
  rw [show ((a : ℂ) ^ 2)⁻¹ * (2 : ℂ) ^ (2 * u / (a : ℂ)) * (classicalMultipleT [2] : ℂ) *
        Complex.exp (∑' m : ℕ,
          (4 * ((2 : ℂ) ^ (m + 1) - 1) * (classicalMultipleT [m + 2] : ℂ)) /
            (((m + 2 : ℕ) : ℂ) * (a : ℂ) ^ (m + 2) * ((2 : ℂ) ^ (m + 2) - 1)) * u ^ (m + 2)) =
        K₀ * ((2 : ℂ) ^ (2 * u / (a : ℂ)) *
          Complex.exp (∑' m : ℕ,
            (4 * ((2 : ℂ) ^ (m + 1) - 1) * (classicalMultipleT [m + 2] : ℂ)) /
              (((m + 2 : ℕ) : ℂ) * (a : ℂ) ^ (m + 2) * ((2 : ℂ) ^ (m + 2) - 1)) *
              u ^ (m + 2))) by simp only [K₀]; ring,
    hexp_α, hexp_S, tsum_mul_tsum_of_summable_norm hα_sum hE_sum, ← antiSplitEquiv.symm.tsum_eq,
    hsig_prod_norm.of_norm.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable), ← tsum_mul_left]
  refine tsum_congr fun d ↦ ?_
  rw [tsum_fintype]
  simp only [antiSplitEquiv, Equiv.coe_fn_symm_mk]
  rw [Finset.sum_coe_sort (s := Finset.range (d + 1))
    (f := fun n ↦ ((n.factorial : ℂ)⁻¹ * α ^ n) * u ^ n *
      (weightedExpSum a (d - n) * u ^ (d - n)))]
  change K₀ * _ = K₀ * (∑ n ∈ Finset.range (d + 1),
    ((n.factorial : ℂ)⁻¹ * α ^ n) * weightedExpSum a (d - n)) * u ^ d
  rw [mul_assoc K₀ (∑ n ∈ Finset.range (d + 1), _) (u ^ d), Finset.sum_mul, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn' := Finset.mem_range.mp hn
  have hpow : u ^ n * u ^ (d - n) = u ^ d := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  calc K₀ * (((n.factorial : ℂ)⁻¹ * α ^ n) * u ^ n * (weightedExpSum a (d - n) * u ^ (d - n)))
      = K₀ * (((n.factorial : ℂ)⁻¹ * α ^ n) * weightedExpSum a (d - n) *
          (u ^ n * u ^ (d - n))) := by ring
    _ = _ := by rw [hpow]

private lemma two_pow_sub_one_ne_zero {x : ℕ} (hx : 1 ≤ x) : (2 : ℂ) ^ x - 1 ≠ 0 := fun h0 ↦ by
  have hgt : (1 : ℝ) < (2 : ℝ) ^ x :=
    lt_of_lt_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) hx)
  have hre := congrArg Complex.re h0
  rw [sub_re, one_re, zero_re, show ((2 : ℂ) ^ x).re = (2 : ℝ) ^ x by norm_cast] at hre
  linarith

private lemma list_prod_weightedLogCoeff {a : ℕ} (ha : 1 ≤ a) (t : List ℕ)
    (ht : ∀ c ∈ t, 2 ≤ c) :
    (t.map (weightedLogCoeff a)).prod =
      (2 : ℂ) ^ (2 * t.length) *
        (t.map fun c ↦ ((2 : ℂ) ^ (c - 1) - 1)).prod *
        (t.map fun c ↦ (classicalMultipleT [c] : ℂ)).prod /
        ((a : ℂ) ^ t.sum * (t.map fun c : ℕ ↦ (c : ℂ)).prod *
          (t.map fun c ↦ ((2 : ℂ) ^ c - 1)).prod) := by
  have ha_ne : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction t with
  | nil => simp
  | cons c ts ih =>
    have hc2 : 2 ≤ c := ht c (by simp)
    have hts : ∀ x ∈ ts, 2 ≤ x := fun x hx ↦ ht x (by simp [hx])
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons, ih hts,
      weightedLogCoeff]
    have h4 : (2 : ℂ) ^ (2 * (ts.length + 1)) = 4 * (2 : ℂ) ^ (2 * ts.length) := by
      rw [mul_add, mul_one, pow_add]; norm_num; ring
    rw [h4, pow_add (a : ℂ) c ts.sum]
    have hc_ne : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2c_ne : (2 : ℂ) ^ c - 1 ≠ 0 := two_pow_sub_one_ne_zero (by omega)
    have ha_pow_ne : (a : ℂ) ^ c ≠ 0 := pow_ne_zero c ha_ne
    have ha_sum_ne : (a : ℂ) ^ ts.sum ≠ 0 := pow_ne_zero ts.sum ha_ne
    have hts_c_ne : (ts.map fun x : ℕ ↦ (x : ℂ)).prod ≠ 0 :=
      List.prod_ne_zero fun h0 ↦ by
        rcases List.mem_map.mp h0 with ⟨x, hx, hx0⟩
        have := hts x hx; exact (Nat.cast_ne_zero (R := ℂ)).mpr (by omega : x ≠ 0) hx0
    have hts_2_ne : (ts.map fun x : ℕ ↦ ((2 : ℂ) ^ x - 1)).prod ≠ 0 :=
      List.prod_ne_zero fun h0 ↦ by
        rcases List.mem_map.mp h0 with ⟨x, hx, hx0⟩
        have := hts x hx; exact two_pow_sub_one_ne_zero (by omega : 1 ≤ x) hx0
    field_simp [hc_ne, h2c_ne, ha_pow_ne, ha_sum_ne, hts_c_ne, hts_2_ne]

/-- Weighted sum formula for interpolated multiple $t$-values of level $2a$: for every integer
$a \ge 1$, weight $k \ge 2$, and complex interpolation parameter $r$,
$$\sum_{n=1}^{k-1} (1 - 2r)^{k-n-1} 2^{n-1}
    \sum_{\mathbf{k} \in I_0(k, n)} t_{2a, a}^r(\mathbf{k})
  = \sum_{\substack{n + n_1 + \cdots + n_m = k - 2 \\ n, m \ge 0,\; n_i \ge 2}}
    \frac{2^{n+2m} \prod_{i=1}^m (2^{n_i - 1} - 1)}
      {a^k n! m! \prod_{i=1}^m n_i (2^{n_i} - 1)}
    t(2) \left(\prod_{i=1}^m t(n_i)\right) (\log 2)^n.$$ -/
theorem corollary_3_4 {a k : ℕ} (ha : 1 ≤ a) (hk : 2 ≤ k) (r : ℂ) :
    (∑ n ∈ Finset.Icc 1 (k - 1),
      (1 - 2 * r) ^ (k - n - 1) * (2 : ℂ) ^ (n - 1) *
        ∑ idx ∈ admissibleIndexSetDepth k n, interpolatedMultipleTValue (2 * a) a r idx) =
    ∑ p ∈ weightedSumTuples (k - 2),
      ((2 : ℂ) ^ (p.1 + 2 * p.2.length) *
        (p.2.map fun c ↦ ((2 : ℂ) ^ (c - 1) - 1)).prod /
        ((a : ℂ) ^ k * (p.1.factorial : ℂ) * (p.2.length.factorial : ℂ) *
          (p.2.map fun c : ℕ ↦ (c : ℂ)).prod *
          (p.2.map fun c ↦ ((2 : ℂ) ^ c - 1)).prod) *
        (classicalMultipleT [2] : ℂ) *
        (p.2.map fun c ↦ (classicalMultipleT [c] : ℂ)).prod *
        ((Real.log 2 : ℂ) ^ p.1)) := by
  set ρ : ℝ := min (genRadius r / (2 * (1 + ‖1 - 2 * r‖))) ((a : ℝ) / 2)
  have hρ_pos : 0 < ρ :=
    lt_min (div_pos (genRadius_pos r) (by linarith [norm_nonneg (1 - 2 * r)])) (by positivity)
  have ha_ne : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let L : ℕ → ℂ := fun d ↦
    ∑ n ∈ Finset.Icc 1 (d + 1),
      (1 - 2 * r) ^ (d + 1 - n) * (2 : ℂ) ^ (n - 1) *
        ∑ idx ∈ admissibleIndexSetDepth (d + 2) n, interpolatedMultipleTValue (2 * a) a r idx
  have hcoeff := eq_of_tsum_pow_eq (L := L) (R := weightedRhsCoeff a) hρ_pos
    (fun u hu ↦ (lhs_power_series_expansion ha (lt_of_lt_of_le hu (min_le_left _ _))).1)
    (fun u hu ↦ (rhs_power_series_expansion ha (lt_of_lt_of_le hu (min_le_right _ _))).1)
    (fun u hu ↦ by
      rw [← (lhs_power_series_expansion ha (lt_of_lt_of_le hu (min_le_left _ _))).2,
        corollary_3_3 ha hu,
        (rhs_power_series_expansion ha (lt_of_lt_of_le hu (min_le_right _ _))).2])
    (k - 2)
  have hL_eq : L (k - 2) =
      ∑ n ∈ Finset.Icc 1 (k - 1),
        (1 - 2 * r) ^ (k - n - 1) * (2 : ℂ) ^ (n - 1) *
          ∑ idx ∈ admissibleIndexSetDepth k n, interpolatedMultipleTValue (2 * a) a r idx := by
    simp only [L]
    rw [show k - 2 + 1 = k - 1 by omega, show k - 2 + 2 = k by omega]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [show k - 1 - n = k - n - 1 by omega]
  rw [← hL_eq, hcoeff, sum_weightedSumTuples]
  simp only [weightedRhsCoeff, weightedExpSum, weightedExpCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn' := Finset.mem_range.mp hn
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l hl ↦ ?_
  rcases mem_geTwoCompositionsLen.mp hl with ⟨hl2, hlsum, hllen⟩
  rw [list_prod_weightedLogCoeff ha l hl2, ← hllen]
  have ha_exp : (a : ℂ) ^ 2 * (a : ℂ) ^ n * (a : ℂ) ^ l.sum = (a : ℂ) ^ k := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have h2_exp : (2 : ℂ) ^ n * (2 : ℂ) ^ (2 * l.length) = (2 : ℂ) ^ (n + 2 * l.length) := by
    rw [← pow_add]
  have hn_fac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hm_fac : (l.length.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr l.length.factorial_ne_zero
  have hl_c_ne : (l.map fun x : ℕ ↦ (x : ℂ)).prod ≠ 0 :=
    List.prod_ne_zero fun h0 ↦ by
      rcases List.mem_map.mp h0 with ⟨x, hx, hx0⟩
      have := hl2 x hx; exact (Nat.cast_ne_zero (R := ℂ)).mpr (by omega : x ≠ 0) hx0
  have hl_2_ne : (l.map fun x : ℕ ↦ ((2 : ℂ) ^ x - 1)).prod ≠ 0 :=
    List.prod_ne_zero fun h0 ↦ by
      rcases List.mem_map.mp h0 with ⟨x, hx, hx0⟩
      have := hl2 x hx; exact two_pow_sub_one_ne_zero (by omega : 1 ≤ x) hx0
  simp only [div_pow, mul_pow]
  rw [← ha_exp, ← h2_exp]
  field_simp [ha_ne, hn_fac, hm_fac, hl_c_ne, hl_2_ne]

/-! ### 5. Example 3.5: Explicit Weighted Sum Formulas at Weights $k = 3$ and $k = 4$ -/

/-- Weighted sum identities at weight $k = 3$ for classical multiple $t$-values and multiple
$t$-star values:
$$t(3) + 2 t(2, 1) = -t^\star(3) + 2 t^\star(2, 1) = 2 t(2) \log 2.$$ -/
theorem example_3_5_k3 :
    classicalMultipleT [3] + 2 * classicalMultipleT [2, 1] =
      2 * classicalMultipleT [2] * Real.log 2 ∧
    -classicalMultipleTStar [3] + 2 * classicalMultipleTStar [2, 1] =
      2 * classicalMultipleT [2] * Real.log 2 := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have hlog2 : ((Real.log 2 : ℝ) : ℂ) = Complex.log 2 := by
    have h := Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)
    norm_cast at h
  have hgeneral : ∀ r : ℂ,
      (1 - 2 * r) * interpolatedMultipleTValue 2 1 r [3] +
          2 * interpolatedMultipleTValue 2 1 r [2, 1] =
        2 * (classicalMultipleT [2] : ℂ) * (Real.log 2 : ℂ) := fun r ↦ by
    have h := corollary_3_4 (a := 1) (k := 3) le_rfl (by omega) r
    simp only [show 2 * 1 = 2 by norm_num, show 3 - 1 = 2 by norm_num,
      show 3 - 2 = 1 by norm_num, hIcc, weightedSumTuples_one, Finset.sum_pair (by decide : 1 ≠ 2),
      admissibleIndexSetDepth_three_one, admissibleIndexSetDepth_three_two,
      Finset.sum_singleton] at h
    norm_num at h
    rw [interpolatedMultipleTValue_singleton, Complex.coe_algebraMap, hlog2]
    linear_combination h
  constructor
  · apply Complex.ofReal_injective
    have h0 := hgeneral 0
    simp only [interpolatedMultipleTValue_zero, Complex.coe_algebraMap, ← classicalMultipleT_def,
      mul_zero, sub_zero, one_mul] at h0
    push_cast; exact h0
  · apply Complex.ofReal_injective
    have h1 := hgeneral 1
    rw [interpolatedMultipleTValue_one le_rfl (by omega) (by simp : IsAdmissible [3]),
      interpolatedMultipleTValue_one le_rfl (by omega) (by simp : IsAdmissible [2, 1])] at h1
    simp only [Complex.coe_algebraMap, ← classicalMultipleTStar_def] at h1
    push_cast; linear_combination h1

/-- Weighted sum identities at weight $k = 4$ for classical multiple $t$-values and multiple
$t$-star values:
$$t(4) + 2(t(3, 1) + t(2, 2)) + 4 t(2, 1, 1)
  = t^\star(4) - 2(t^\star(3, 1) + t^\star(2, 2)) + 4 t^\star(2, 1, 1)
  = \frac{2}{3} t(2)^2 + 2 t(2) (\log 2)^2.$$ -/
theorem example_3_5_k4 :
    classicalMultipleT [4] + 2 * (classicalMultipleT [3, 1] + classicalMultipleT [2, 2]) +
        4 * classicalMultipleT [2, 1, 1] =
      2 / 3 * (classicalMultipleT [2]) ^ 2 + 2 * classicalMultipleT [2] * (Real.log 2) ^ 2 ∧
    classicalMultipleTStar [4] -
        2 * (classicalMultipleTStar [3, 1] + classicalMultipleTStar [2, 2]) +
        4 * classicalMultipleTStar [2, 1, 1] =
      2 / 3 * (classicalMultipleT [2]) ^ 2 + 2 * classicalMultipleT [2] * (Real.log 2) ^ 2 := by
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hlog2 : ((Real.log 2 : ℝ) : ℂ) = Complex.log 2 := by
    have h := Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)
    norm_cast at h
  have hgeneral : ∀ r : ℂ,
      (1 - 2 * r) ^ 2 * interpolatedMultipleTValue 2 1 r [4] +
          (1 - 2 * r) * 2 * (interpolatedMultipleTValue 2 1 r [3, 1] +
            interpolatedMultipleTValue 2 1 r [2, 2]) +
          4 * interpolatedMultipleTValue 2 1 r [2, 1, 1] =
        2 / 3 * (classicalMultipleT [2] : ℂ) ^ 2 +
          2 * (classicalMultipleT [2] : ℂ) * (Real.log 2 : ℂ) ^ 2 := fun r ↦ by
    have h := corollary_3_4 (a := 1) (k := 4) le_rfl (by omega) r
    simp only [show 2 * 1 = 2 by norm_num, show 4 - 1 = 3 by norm_num,
      show 4 - 2 = 2 by norm_num, hIcc, weightedSumTuples_two,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
      Finset.sum_pair (by decide : ((2 : ℕ), ([] : List ℕ)) ≠ (0, [2])),
      admissibleIndexSetDepth_four_one, admissibleIndexSetDepth_four_two,
      admissibleIndexSetDepth_four_three, Finset.sum_singleton,
      Finset.sum_pair (by decide : ([3, 1] : List ℕ) ≠ [2, 2])] at h
    norm_num at h
    rw [interpolatedMultipleTValue_singleton, Complex.coe_algebraMap, hlog2]
    linear_combination h
  constructor
  · apply Complex.ofReal_injective
    have h0 := hgeneral 0
    simp only [interpolatedMultipleTValue_zero, Complex.coe_algebraMap, ← classicalMultipleT_def,
      mul_zero, sub_zero, one_pow, one_mul] at h0
    push_cast; exact h0
  · apply Complex.ofReal_injective
    have h1 := hgeneral 1
    rw [interpolatedMultipleTValue_one le_rfl (by omega) (by simp : IsAdmissible [4]),
      interpolatedMultipleTValue_one le_rfl (by omega) (by simp : IsAdmissible [3, 1]),
      interpolatedMultipleTValue_one le_rfl (by omega) (by simp : IsAdmissible [2, 2]),
      interpolatedMultipleTValue_one le_rfl (by omega) (by simp : IsAdmissible [2, 1, 1])] at h1
    simp only [Complex.coe_algebraMap, ← classicalMultipleTStar_def] at h1
    push_cast; linear_combination h1

end Papers.arxiv_2504_14599
