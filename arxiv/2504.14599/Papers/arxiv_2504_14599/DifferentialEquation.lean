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

public import Papers.arxiv_2504_14599.PolylogDeriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Generating-Function Power Series and Second-Order ODE (Proposition 2.2)

This module establishes the power-series expansion and differentiability of $\Phi^r(u, v, w; z)$,
the coupled first-order differential equations for $\Phi^r(z)$ and $\Phi_0^r(z)$, and the
second-order linear differential equation (Proposition 2.2, Eq. (2.4)) from Zhonghua Li and
Zhenlu Wang (`arXiv:2504.14599`, Section 2).

## Main declarations

* `genFuncCoeff`, `genFunc_eq_one_add_tsum_pow`, `hasDerivAt_genFunc`: joint shift coefficient,
  power series, and differentiability of $\Phi^r$.
* `mul_deriv_genFunc₀_eq`, `deriv_genFunc₀_eq`, `deriv_genFunc_sub_sq_mul_genFunc₀_eq`:
  coupled first-order ODEs for $\Phi^r$ and $\Phi_0^r$.
* `proposition_2_2`: the second-order differential equation Eq. (2.4) for $\Phi_0^r(z)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.14599`), Section 2
(lines 259–277).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_14599

open scoped BigOperators Topology
open Filter Finset

/-! ### 1. Generating-Function Power Series and Coupled First-Order ODEs -/

/-- Joint coefficient of $z^{qN + a}$ in the generating function `genFunc`. -/
noncomputable def genFuncCoeff (N a : ℕ) (r u v w : ℂ) (q : ℕ) : ℂ :=
  ∑' t : {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ t.2.2 ≤ t.2.1},
    (∑ idx ∈ indexSet t.1.1 t.1.2.1 t.1.2.2, interpTLogShiftCoeff N a r idx q) *
      u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2)

/-- Definitional expansion of `genFuncCoeff`. -/
theorem genFuncCoeff_def (N a : ℕ) (r u v w : ℂ) (q : ℕ) :
    genFuncCoeff N a r u v w q =
      ∑' t : {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ t.2.2 ≤ t.2.1},
        (∑ idx ∈ indexSet t.1.1 t.1.2.1 t.1.2.2, interpTLogShiftCoeff N a r idx q) *
          u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2) := by
  rfl

private def genIdxEquiv :
    {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ t.2.2 ≤ t.2.1} ≃ ℕ × ℕ × ℕ where
  toFun t := (t.1.1 - t.1.2.1 - t.1.2.2, t.1.2.1 - t.1.2.2, t.1.2.2)
  invFun p := ⟨(p.1 + p.2.1 + 2 * p.2.2, p.2.1 + p.2.2, p.2.2), by dsimp; omega, by dsimp; omega⟩
  left_inv t := by rcases t with ⟨⟨k, n, s⟩, h1, h2⟩; dsimp at h1 h2; ext <;> dsimp <;> omega
  right_inv p := by rcases p with ⟨a₁, a₂, a₃⟩; ext <;> dsimp <;> omega

private def genIdx₀Equiv :
    {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1} ≃ ℕ × ℕ × ℕ where
  toFun t := (t.1.1 - t.1.2.1 - t.1.2.2, t.1.2.1 - t.1.2.2, t.1.2.2 - 1)
  invFun p := ⟨(p.1 + p.2.1 + 2 * (p.2.2 + 1), p.2.1 + (p.2.2 + 1), p.2.2 + 1),
    by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
  left_inv t := by
    rcases t with ⟨⟨k, n, s⟩, h1, h2, h3⟩; dsimp at h1 h2 h3; ext <;> dsimp <;> omega
  right_inv p := by rcases p with ⟨a₁, a₂, a₃⟩; ext <;> dsimp <;> omega

private lemma summable_half_triple :
    Summable (fun p : ℕ × ℕ × ℕ ↦
      (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2.1 * (1 / 2 : ℝ) ^ p.2.2) := by
  have h1 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h2 : Summable (fun q : ℕ × ℕ ↦ (1 / 2 : ℝ) ^ q.1 * (1 / 2 : ℝ) ^ q.2) :=
    summable_mul_of_summable_norm (by simpa using h1) (by simpa using h1)
  simpa only [mul_assoc] using summable_mul_of_summable_norm (by simpa using h1)
    (h2.congr fun _ ↦ (Real.norm_of_nonneg (by positivity)).symm)

private lemma genRadius_ratios {r u v w : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r) :
    2 * ‖u‖ ≤ 1 / 2 ∧ 2 * (2 + ‖r‖) * ‖v‖ ≤ 1 / 2 ∧ 4 * (2 + ‖r‖) * ‖w‖ ^ 2 ≤ 1 / 2 := by
  rw [genRadius_def] at hu hv hw
  have hR : (1 : ℝ) ≤ 1 + ‖r‖ := by linarith [norm_nonneg r]
  have h2r : 2 + ‖r‖ ≤ 2 * (1 + ‖r‖) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have : (8 * (1 + ‖r‖))⁻¹ ≤ 1 / 8 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    linarith
  · calc 2 * (2 + ‖r‖) * ‖v‖ ≤ 2 * (2 * (1 + ‖r‖)) * (8 * (1 + ‖r‖))⁻¹ := by gcongr
      _ = 1 / 2 := by field_simp; ring
  · calc 4 * (2 + ‖r‖) * ‖w‖ ^ 2 ≤ 4 * (2 * (1 + ‖r‖)) * ((8 * (1 + ‖r‖))⁻¹) ^ 2 := by gcongr
      _ = (8 * (1 + ‖r‖))⁻¹ := by field_simp; ring
      _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)

private lemma norm_sum_interpTLogShiftCoeff_indexSet_le {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    (r : ℂ) (k n s q : ℕ) :
    ‖∑ idx ∈ indexSet k n s, interpTLogShiftCoeff N a r idx q‖ ≤
      (2 : ℝ) ^ k * (2 + ‖r‖) ^ n := by
  have hcard : ((indexSet k n s).card : ℝ) ≤ (2 : ℝ) ^ k := by
    have hsub : indexSet k n s ⊆ positiveCompositions n k := fun l hl ↦ by
      rcases mem_indexSet.mp hl with ⟨hi, hw, hd, _⟩
      exact mem_positiveCompositions.mpr ⟨hi, hw, hd⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (card_positiveCompositions_le n k)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ idx ∈ indexSet k n s, ‖interpTLogShiftCoeff N a r idx q‖
      ≤ ∑ _idx ∈ indexSet k n s, (2 + ‖r‖) ^ n := by
        refine Finset.sum_le_sum fun idx hidx ↦ ?_
        rcases mem_indexSet.mp hidx with ⟨hi, _, hd, _⟩
        cases idx with
        | nil => simp only [interpTLogShiftCoeff_nil, norm_zero]; positivity
        | cons k₁ rest =>
          rw [isIndex_cons] at hi
          have h2n : (2 + ‖r‖) ^ rest.length ≤ (2 + ‖r‖) ^ n :=
            pow_le_pow_right₀ (by linarith [norm_nonneg r])
              (by rw [indexDepth_def] at hd; simp at hd; omega)
          exact (norm_interpTLogShiftCoeff_le_pow ha1 haN r hi.1 hi.2 q).trans h2n
    _ = ((indexSet k n s).card : ℝ) * (2 + ‖r‖) ^ n := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ k * (2 + ‖r‖) ^ n := by gcongr

private lemma genFuncCoeff_term_bound {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r)
    (p : ℕ × ℕ × ℕ) (q : ℕ) :
    let t := genIdxEquiv.symm p
    ‖(∑ idx ∈ indexSet t.1.1 t.1.2.1 t.1.2.2, interpTLogShiftCoeff N a r idx q) *
        u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2)‖ ≤
      (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2.1 * (1 / 2 : ℝ) ^ p.2.2 := by
  rcases p with ⟨a₁, a₂, a₃⟩; dsimp only
  set k := a₁ + a₂ + 2 * a₃; set n := a₂ + a₃; set s := a₃
  have hrat := genRadius_ratios hu hv hw
  have hsub : k - n - s = a₁ ∧ n - s = a₂ := by omega
  change ‖(∑ idx ∈ indexSet k n s, interpTLogShiftCoeff N a r idx q) *
    u ^ (k - n - s) * v ^ (n - s) * w ^ (2 * s)‖ ≤ _
  rw [hsub.1, hsub.2, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  calc ‖∑ idx ∈ indexSet k n s, interpTLogShiftCoeff N a r idx q‖ *
          ‖u‖ ^ a₁ * ‖v‖ ^ a₂ * ‖w‖ ^ (2 * a₃)
      ≤ ((2 : ℝ) ^ k * (2 + ‖r‖) ^ n) * ‖u‖ ^ a₁ * ‖v‖ ^ a₂ * ‖w‖ ^ (2 * a₃) := by
        gcongr; exact norm_sum_interpTLogShiftCoeff_indexSet_le ha1 haN r k n s q
    _ = (2 * ‖u‖) ^ a₁ * (2 * (2 + ‖r‖) * ‖v‖) ^ a₂ * (4 * (2 + ‖r‖) * ‖w‖ ^ 2) ^ a₃ := by
        simp only [k, n, pow_add, pow_mul, mul_pow]; norm_num; ring
    _ ≤ (1 / 2 : ℝ) ^ a₁ * (1 / 2 : ℝ) ^ a₂ * (1 / 2 : ℝ) ^ a₃ := by
        gcongr
        · exact hrat.1
        · exact hrat.2.1
        · exact hrat.2.2

private lemma summable_genFuncCoeff_terms {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r) (q : ℕ) :
    Summable (fun t : {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ t.2.2 ≤ t.2.1} ↦
      (∑ idx ∈ indexSet t.1.1 t.1.2.1 t.1.2.2, interpTLogShiftCoeff N a r idx q) *
        u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2)) := by
  rw [← genIdxEquiv.symm.summable_iff]
  exact (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun p ↦ genFuncCoeff_term_bound ha1 haN hu hv hw p q) summable_half_triple).of_norm

private lemma norm_genFuncCoeff_le {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r) (q : ℕ) :
    ‖genFuncCoeff N a r u v w q‖ ≤
      ∑' p : ℕ × ℕ × ℕ, (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2.1 * (1 / 2 : ℝ) ^ p.2.2 := by
  rw [genFuncCoeff_def, ← Equiv.tsum_eq genIdxEquiv.symm]
  have hsn : Summable (fun p : ℕ × ℕ × ℕ ↦
      ‖(∑ idx ∈ indexSet (genIdxEquiv.symm p).1.1 (genIdxEquiv.symm p).1.2.1
          (genIdxEquiv.symm p).1.2.2, interpTLogShiftCoeff N a r idx q) *
        u ^ ((genIdxEquiv.symm p).1.1 - (genIdxEquiv.symm p).1.2.1 -
          (genIdxEquiv.symm p).1.2.2) *
        v ^ ((genIdxEquiv.symm p).1.2.1 - (genIdxEquiv.symm p).1.2.2) *
        w ^ (2 * (genIdxEquiv.symm p).1.2.2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun p ↦ genFuncCoeff_term_bound ha1 haN hu hv hw p q) summable_half_triple
  exact (norm_tsum_le_tsum_norm hsn).trans
    (hsn.tsum_le_tsum (fun p ↦ genFuncCoeff_term_bound ha1 haN hu hv hw p q) summable_half_triple)

private lemma sumInterpolatedTLog_eq_tsum_of_ne_zero {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    (r : ℂ) {k n s : ℕ} (hn : n ≠ 0) {z : ℂ} (hz : ‖z‖ < 1) :
    sumInterpolatedTLog N a r k n s z =
      ∑' q : ℕ, (∑ idx ∈ indexSet k n s, interpTLogShiftCoeff N a r idx q) *
        z ^ (q * N + a) := by
  rw [sumInterpolatedTLog_def]; simp_rw [Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun idx hidx ↦ ?_)]
  · refine Finset.sum_congr rfl fun idx hidx ↦ ?_
    rcases mem_indexSet.mp hidx with ⟨hi, _, hd, _⟩
    cases idx with
    | nil => simp [indexDepth_def] at hd; exact (hn hd.symm).elim
    | cons k₁ rest => exact interpolatedMultipleTLog_eq_tsum_shiftCoeff ha1 haN r hi hz
  · rcases mem_indexSet.mp hidx with ⟨hi, _, hd, _⟩
    cases idx with
    | nil => simp [indexDepth_def] at hd; exact (hn hd.symm).elim
    | cons k₁ rest =>
      rw [isIndex_cons] at hi
      refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_)
        ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left
          ((2 + ‖r‖) ^ rest.length))).of_norm
      rw [norm_mul, norm_pow]
      exact mul_le_mul (norm_interpTLogShiftCoeff_le_pow ha1 haN r hi.1 hi.2 q)
        (pow_le_pow_of_le_one (norm_nonneg z) hz.le (by nlinarith))
        (by positivity) (by positivity)

/-- Power-series expansion of `genFunc` on `‖z‖ < 1`:
$$\Phi^r(u, v, w; z) = 1 + \sum_{q = 0}^\infty c_q(u, v, w) z^{qN + a}.$$ -/
theorem genFunc_eq_one_add_tsum_pow {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w z : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r) (hz : ‖z‖ < 1) :
    genFunc N a r u v w z = 1 + ∑' q : ℕ, genFuncCoeff N a r u v w q * z ^ (q * N + a) := by
  let T := {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ t.2.2 ≤ t.2.1}
  let t0 : T := ⟨(0, 0, 0), by simp⟩
  let F : T → ℕ → ℂ := fun t q ↦
    (∑ idx ∈ indexSet t.1.1 t.1.2.1 t.1.2.2, interpTLogShiftCoeff N a r idx q) *
      u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2) *
      z ^ (q * N + a)
  have hdbl : Summable (Function.uncurry F) := by
    let e := genIdxEquiv.symm.prodCongr (Equiv.refl ℕ)
    rw [← e.summable_iff]
    have hmaj : Summable (fun x : (ℕ × ℕ × ℕ) × ℕ ↦
        ((1 / 2 : ℝ) ^ x.1.1 * (1 / 2 : ℝ) ^ x.1.2.1 * (1 / 2 : ℝ) ^ x.1.2.2) * ‖z‖ ^ x.2) :=
      summable_mul_of_summable_norm
        (summable_half_triple.congr fun _ ↦ (Real.norm_of_nonneg (by positivity)).symm)
        ((summable_geometric_of_lt_one (norm_nonneg z) hz).congr fun _ ↦
          (Real.norm_of_nonneg (by positivity)).symm)
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hmaj).of_norm
    rcases x with ⟨p, q⟩
    simp only [Function.comp_apply, Function.uncurry, F, e, Equiv.prodCongr_apply,
      Equiv.refl_apply, Prod.map_apply]
    rw [norm_mul, norm_pow]
    exact mul_le_mul (genFuncCoeff_term_bound ha1 haN hu hv hw p q)
      (pow_le_pow_of_le_one (norm_nonneg z) hz.le (by nlinarith))
      (by positivity) (by positivity)
  have hsum_t : Summable (fun t : T ↦ ∑' q : ℕ, F t q) := by
    rw [← genIdxEquiv.symm.summable_iff]
    set S := ∑' q : ℕ, ‖z‖ ^ q
    refine Summable.of_norm_bounded (summable_half_triple.mul_right S) fun p ↦ ?_
    have hqsum : Summable (fun q : ℕ ↦ ‖F (genIdxEquiv.symm p) q‖) :=
      hdbl.norm.prod_factor (genIdxEquiv.symm p)
    refine (norm_tsum_le_tsum_norm hqsum).trans ?_
    have hmul : (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2.1 * (1 / 2 : ℝ) ^ p.2.2 * S =
        ∑' q : ℕ, ((1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2.1 * (1 / 2 : ℝ) ^ p.2.2) * ‖z‖ ^ q :=
      tsum_mul_left.symm
    rw [hmul]
    refine Summable.tsum_le_tsum (fun q ↦ ?_) hqsum
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left _)
    dsimp only [F]; rw [norm_mul, norm_pow]
    exact mul_le_mul (genFuncCoeff_term_bound ha1 haN hu hv hw p q)
      (pow_le_pow_of_le_one (norm_nonneg z) hz.le (by nlinarith))
      (by positivity) (by positivity)
  have hcomm : (∑' t : T, ∑' q : ℕ, F t q) = ∑' q : ℕ, ∑' t : T, F t q := by
    simpa only [Function.uncurry] using hdbl.tsum_comm.symm
  have hgen : genFunc N a r u v w z =
      ∑' t : T, ((if t = t0 then (1 : ℂ) else 0) + ∑' q : ℕ, F t q) := by
    rw [genFunc_def]
    refine tsum_congr fun t ↦ ?_
    by_cases ht0 : t = t0
    · subst ht0
      have hF0 : ∀ q : ℕ, F t0 q = 0 := fun q ↦ by simp [F, t0]
      simp [t0, hF0]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (ht0 h).elim), zero_add]
      by_cases hn : t.1.2.1 = 0
      · have hkpos : t.1.1 ≠ 0 := by
          intro hk0; apply ht0; apply Subtype.ext
          have hs0 : t.1.2.2 = 0 := by have := t.2.2; omega
          rcases t with ⟨⟨k, n, s⟩, _, _⟩; simp_all [t0]
        have hempty : indexSet t.1.1 t.1.2.1 t.1.2.2 = ∅ := by
          ext l; simp only [mem_indexSet, notMem_empty, iff_false]; rintro ⟨_, hw', hd', _⟩
          rw [hn, indexDepth_def] at hd'
          have hl := List.eq_nil_of_length_eq_zero hd'
          subst hl; rw [indexWeight_nil] at hw'; exact hkpos hw'.symm
        simp [sumInterpolatedTLog_def, F, hempty]
      · rw [sumInterpolatedTLog_eq_tsum_of_ne_zero ha1 haN r hn hz,
          ← tsum_mul_right, ← tsum_mul_right, ← tsum_mul_right]
        exact tsum_congr fun q ↦ by simp only [F]; ring
  have hite : Summable (fun t : T ↦ if t = t0 then (1 : ℂ) else 0) :=
    (hasSum_ite_eq t0 (1 : ℂ)).summable
  rw [hgen, hite.tsum_add hsum_t, tsum_ite_eq, hcomm]
  congr 1; refine tsum_congr fun q ↦ ?_
  rw [genFuncCoeff_def, ← tsum_mul_right]

/-- Term-by-term first derivative of `genFunc` on the open unit disk `‖z‖ < 1`. -/
theorem hasDerivAt_genFunc {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w z : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r) (hz : ‖z‖ < 1) :
    HasDerivAt (genFunc N a r u v w)
      (∑' q : ℕ, genFuncCoeff N a r u v w q * ((q * N + a : ℕ) : ℂ) * z ^ (q * N + a - 1)) z := by
  set B := ∑' p : ℕ × ℕ × ℕ, (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2.1 * (1 / 2 : ℝ) ^ p.2.2
  have hB : 0 ≤ B := tsum_nonneg fun _ ↦ by positivity
  have hd := (hasDerivAt_tsum_shift_pow ha1 haN (c := genFuncCoeff N a r u v w) hB
    (fun q ↦ norm_genFuncCoeff_le ha1 haN hu hv hw q) hz).const_add (1 : ℂ)
  refine hd.congr_of_eventuallyEq ?_
  have hzball : z ∈ Metric.ball (0 : ℂ) 1 := by rwa [Metric.mem_ball, dist_zero_right]
  filter_upwards [Metric.isOpen_ball.mem_nhds hzball] with y hy
  rw [Metric.mem_ball, dist_zero_right] at hy
  exact genFunc_eq_one_add_tsum_pow ha1 haN hu hv hw hy

private lemma genFunc₀Coeff_term_bound {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r)
    (p : ℕ × ℕ × ℕ) (q : ℕ) :
    let t := genIdx₀Equiv.symm p
    ‖(∑ idx ∈ admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2, interpTLogShiftCoeff N a r idx q) *
        u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2 - 2)‖ ≤
      4 * ((1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2.1 * (1 / 2 : ℝ) ^ p.2.2) := by
  rcases p with ⟨a₁, a₂, a₃⟩; dsimp only
  set k := a₁ + a₂ + 2 * (a₃ + 1); set n := a₂ + (a₃ + 1); set s := a₃ + 1
  have hrat := genRadius_ratios hu hv hw
  have hsum_bd : ‖∑ idx ∈ admissibleIndexSet k n s, interpTLogShiftCoeff N a r idx q‖ ≤
      (2 : ℝ) ^ k * (2 + ‖r‖) ^ (a₂ + a₃) := by
    have hcard : ((admissibleIndexSet k n s).card : ℝ) ≤ (2 : ℝ) ^ k := by
      have hsub : admissibleIndexSet k n s ⊆ positiveCompositions n k := fun l hl ↦ by
        rcases mem_admissibleIndexSet.mp hl with ⟨ha, hw, hd, _⟩
        exact mem_positiveCompositions.mpr ⟨ha.isIndex, hw, hd⟩
      exact_mod_cast (Finset.card_le_card hsub).trans (card_positiveCompositions_le n k)
    refine (norm_sum_le _ _).trans ?_
    calc ∑ idx ∈ admissibleIndexSet k n s, ‖interpTLogShiftCoeff N a r idx q‖
        ≤ ∑ _idx ∈ admissibleIndexSet k n s, (2 + ‖r‖) ^ (a₂ + a₃) := by
          refine Finset.sum_le_sum fun idx hidx ↦ ?_
          rcases mem_admissibleIndexSet.mp hidx with ⟨hadm, _, hd, _⟩
          cases idx with
          | nil => exact (isAdmissible_nil hadm).elim
          | cons k₁ rest =>
            rw [isAdmissible_cons] at hadm
            have hlen : rest.length = a₂ + a₃ := by rw [indexDepth_def] at hd; simp at hd; omega
            rw [← hlen]
            exact norm_interpTLogShiftCoeff_le_pow ha1 haN r (by omega) hadm.2 q
      _ = ((admissibleIndexSet k n s).card : ℝ) * (2 + ‖r‖) ^ (a₂ + a₃) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ k * (2 + ‖r‖) ^ (a₂ + a₃) := by gcongr
  have hsub : k - n - s = a₁ ∧ n - s = a₂ ∧ 2 * s - 2 = 2 * a₃ := by omega
  change ‖(∑ idx ∈ admissibleIndexSet k n s, interpTLogShiftCoeff N a r idx q) *
    u ^ (k - n - s) * v ^ (n - s) * w ^ (2 * s - 2)‖ ≤ _
  rw [hsub.1, hsub.2.1, hsub.2.2, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  calc ‖∑ idx ∈ admissibleIndexSet k n s, interpTLogShiftCoeff N a r idx q‖ *
          ‖u‖ ^ a₁ * ‖v‖ ^ a₂ * ‖w‖ ^ (2 * a₃)
      ≤ ((2 : ℝ) ^ k * (2 + ‖r‖) ^ (a₂ + a₃)) * ‖u‖ ^ a₁ * ‖v‖ ^ a₂ * ‖w‖ ^ (2 * a₃) := by gcongr
    _ = 4 * ((2 * ‖u‖) ^ a₁ * (2 * (2 + ‖r‖) * ‖v‖) ^ a₂ * (4 * (2 + ‖r‖) * ‖w‖ ^ 2) ^ a₃) := by
        have hk : (2 : ℝ) ^ k = 4 * 2 ^ a₁ * 2 ^ a₂ * 4 ^ a₃ := by
          simp only [k, mul_add, pow_add, pow_mul]; norm_num; ring
        rw [hk, pow_add (2 + ‖r‖) a₂ a₃, pow_mul ‖w‖ 2 a₃, mul_pow, mul_pow, mul_pow, mul_pow,
          mul_pow]; ring
    _ ≤ 4 * ((1 / 2 : ℝ) ^ a₁ * (1 / 2 : ℝ) ^ a₂ * (1 / 2 : ℝ) ^ a₃) := by
        gcongr
        · exact hrat.1
        · exact hrat.2.1
        · exact hrat.2.2

private lemma summable_genFunc₀Coeff_terms {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r) (q : ℕ) :
    Summable (fun t : {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1} ↦
      (∑ idx ∈ admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2, interpTLogShiftCoeff N a r idx q) *
        u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2 - 2)) := by
  rw [← genIdx₀Equiv.symm.summable_iff]
  exact (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun p ↦ genFunc₀Coeff_term_bound ha1 haN hu hv hw p q)
    (summable_half_triple.mul_left 4)).of_norm

private lemma admissibleIndexSet_eq_indexSet_of_height_eq_depth {k n : ℕ} (hn : 1 ≤ n) :
    admissibleIndexSet k n n = indexSet k n n := by
  ext l
  simp only [mem_admissibleIndexSet, mem_indexSet]
  constructor
  · rintro ⟨ha, hw, hd, hh⟩; exact ⟨ha.isIndex, hw, hd, hh⟩
  · rintro ⟨hi, hw, hd, hh⟩
    cases l with
    | nil => simp [indexDepth_def] at hd; omega
    | cons k₁ rest =>
      rw [isIndex_cons] at hi
      have hge2 : ∀ c ∈ k₁ :: rest, 2 ≤ c := by
        have hlen : (k₁ :: rest).countP (fun c ↦ decide (2 ≤ c)) = (k₁ :: rest).length := by
          rw [← indexHeight_def, ← indexDepth_def, hh, hd]
        intro c hc
        exact of_decide_eq_true (List.countP_eq_length.mp hlen c hc)
      exact ⟨isAdmissible_cons.mpr ⟨hge2 k₁ (by simp), hi.2⟩, hw, hd, hh⟩

private lemma genFuncCoeff_sub_sq_mul_genFunc₀Coeff {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {r u v w : ℂ} (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r)
    (q : ℕ) :
    genFuncCoeff N a r u v w q - w ^ 2 * genFunc₀Coeff N a r u v w q =
      ∑' t : {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ t.2.2 ≤ t.2.1},
        (∑ idx ∈ indexSet t.1.1 t.1.2.1 t.1.2.2 \ admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2,
          interpTLogShiftCoeff N a r idx q) *
        u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2) := by
  let T := {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ t.2.2 ≤ t.2.1}
  let T₀ := {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1}
  let g₀ : T → ℂ := fun t ↦
    (∑ idx ∈ admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2, interpTLogShiftCoeff N a r idx q) *
      u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2)
  have hg₀_eq : w ^ 2 * genFunc₀Coeff N a r u v w q = ∑' t : T, g₀ t := by
    rw [genFunc₀Coeff_def, ← tsum_mul_left]
    let emb : T₀ → T := fun t ↦ ⟨t.1, t.2.1, t.2.2.2⟩
    have hinj : Function.Injective emb :=
      fun _ _ hab ↦ Subtype.ext (congrArg (fun p : T ↦ p.1) hab)
    have hsupp : Function.support g₀ ⊆ Set.range emb := by
      intro t ht
      rw [Function.mem_support] at ht
      by_contra hnr
      apply ht
      have hs0 : t.1.2.2 = 0 := by
        by_contra hne; exact hnr ⟨⟨t.1, t.2.1, by omega, t.2.2⟩, Subtype.ext rfl⟩
      have hempty : admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2 = ∅ := by
        ext l; simp only [mem_admissibleIndexSet, notMem_empty, iff_false]
        rintro ⟨ha, _, _, hh⟩; have := ha.one_le_indexHeight; omega
      simp [g₀, hempty]
    rw [← Function.Injective.tsum_eq hinj hsupp]
    refine tsum_congr fun t ↦ ?_
    have hpow : w ^ (2 * t.1.2.2) = w ^ 2 * w ^ (2 * t.1.2.2 - 2) := by
      rw [← pow_add, Nat.add_sub_cancel' (by have := t.2.2.1; omega)]
    simp only [emb, g₀, hpow]; ring
  have hg₀_sum : Summable g₀ := by
    have h := (summable_genFunc₀Coeff_terms ha1 haN hu hv hw q).mul_left (w ^ 2)
    let emb : T₀ → T := fun t ↦ ⟨t.1, t.2.1, t.2.2.2⟩
    have hbij : Function.Injective emb :=
      fun x y hab ↦ Subtype.ext (congrArg (fun p : T ↦ p.1) hab)
    have hsupp : ∀ t : T, t ∉ Set.range emb → g₀ t = 0 := by
      intro t ht
      have hs0 : t.1.2.2 = 0 := by
        by_contra hne
        exact ht ⟨⟨t.1, t.2.1, by omega, t.2.2⟩, Subtype.ext rfl⟩
      have hempty : admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2 = ∅ := by
        ext l; simp only [mem_admissibleIndexSet, notMem_empty, iff_false]
        rintro ⟨ha, _, _, hh⟩; have := ha.one_le_indexHeight; omega
      simp [g₀, hempty]
    rw [← Function.Injective.summable_iff hbij hsupp]
    refine h.congr fun t ↦ ?_
    have hpow : w ^ (2 * t.1.2.2) = w ^ 2 * w ^ (2 * t.1.2.2 - 2) := by
      rw [← pow_add, Nat.add_sub_cancel' (by have := t.2.2.1; omega)]
    simp only [Function.comp_apply, emb, g₀, hpow]; ring
  rw [genFuncCoeff_def, hg₀_eq, ← (summable_genFuncCoeff_terms ha1 haN hu hv hw q).tsum_sub hg₀_sum]
  refine tsum_congr fun t ↦ ?_
  rw [Finset.sum_sdiff_eq_sub (admissibleIndexSet_subset_indexSet t.1.1 t.1.2.1 t.1.2.2)]
  simp only [g₀]; ring

private lemma genFunc₀Coeff_recurrence {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r) (q : ℕ) :
    v * ((q * N + a : ℕ) : ℂ) * genFunc₀Coeff N a r u v w q =
      (genFuncCoeff N a r u v w q - w ^ 2 * genFunc₀Coeff N a r u v w q) +
        u * v * genFunc₀Coeff N a r u v w q := by
  let T := {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ t.2.2 ≤ t.2.1}
  let T₀ := {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1}
  let termA : T₀ → ℂ := fun t ↦
    (∑ idx ∈ indexSet (t.1.1 - 1) t.1.2.1 (t.1.2.2 - 1) \
        admissibleIndexSet (t.1.1 - 1) t.1.2.1 (t.1.2.2 - 1),
      interpTLogShiftCoeff N a r idx q) *
    u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2 + 1) * w ^ (2 * t.1.2.2 - 2)
  let termB : T₀ → ℂ := fun t ↦
    (∑ idx ∈ admissibleIndexSet (t.1.1 - 1) t.1.2.1 t.1.2.2,
      interpTLogShiftCoeff N a r idx q) *
    u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2 + 1) * w ^ (2 * t.1.2.2 - 2)
  have hsumA_eq : (∑' t : T₀, termA t) =
      genFuncCoeff N a r u v w q - w ^ 2 * genFunc₀Coeff N a r u v w q := by
    rw [genFuncCoeff_sub_sq_mul_genFunc₀Coeff ha1 haN hu hv hw q]
    let fA : T₀ → T := fun t ↦
      ⟨(t.1.1 - 1, t.1.2.1, t.1.2.2 - 1),
        by dsimp only; have := t.2.1; have := t.2.2.1; omega,
        by dsimp only; have := t.2.2.2; omega⟩
    have hfA_inj : Function.Injective fA := by
      intro x y hxy
      have hv1 := congrArg (fun p : T ↦ p.1) hxy
      simp only [fA, Prod.mk.injEq] at hv1
      apply Subtype.ext; ext
      · have := x.2.1; have := x.2.2.1; have := y.2.1; have := y.2.2.1; omega
      · exact hv1.2.1
      · have := x.2.2.1; have := y.2.2.1; omega
    have hfA_supp : Function.support (fun t : T ↦
        (∑ idx ∈ indexSet t.1.1 t.1.2.1 t.1.2.2 \ admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2,
          interpTLogShiftCoeff N a r idx q) *
        u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2)) ⊆
        Set.range fA := by
      intro t ht
      rw [Function.mem_support] at ht
      by_contra hnr
      apply ht
      have hge : t.1.2.1 ≤ t.1.2.2 := by
        by_contra hlt
        let t' : T₀ := ⟨(t.1.1 + 1, t.1.2.1, t.1.2.2 + 1), by dsimp only; have := t.2.1; omega,
          by dsimp only; omega, by dsimp only; omega⟩
        exact hnr ⟨t', Subtype.ext (by ext <;> simp [fA, t'])⟩
      have heq : t.1.2.2 = t.1.2.1 := by have := t.2.2; omega
      by_cases hn0 : t.1.2.1 = 0
      · have hzero : (∑ idx ∈ indexSet t.1.1 t.1.2.1 t.1.2.2 \
            admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2, interpTLogShiftCoeff N a r idx q) = 0 := by
          apply Finset.sum_eq_zero; intro idx hidx
          rw [Finset.mem_sdiff, mem_indexSet] at hidx
          have hd := hidx.1.2.2.1; rw [hn0, indexDepth_def] at hd
          rw [List.eq_nil_of_length_eq_zero hd, interpTLogShiftCoeff_nil]
        simp [hzero]
      · have hsub : indexSet t.1.1 t.1.2.1 t.1.2.2 \
            admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2 = ∅ := by
          rw [heq, admissibleIndexSet_eq_indexSet_of_height_eq_depth (by omega), Finset.sdiff_self]
        simp [hsub]
    rw [← Function.Injective.tsum_eq hfA_inj hfA_supp]
    refine tsum_congr fun t ↦ ?_
    have h1 : t.1.1 - 1 - t.1.2.1 - (t.1.2.2 - 1) = t.1.1 - t.1.2.1 - t.1.2.2 := by
      have := t.2.1; have := t.2.2.1; omega
    have h2 : t.1.2.1 - (t.1.2.2 - 1) = t.1.2.1 - t.1.2.2 + 1 := by
      have := t.2.2.1; have := t.2.2.2; omega
    have h3 : 2 * (t.1.2.2 - 1) = 2 * t.1.2.2 - 2 := by have := t.2.2.1; omega
    simp only [fA, termA, h1, h2, h3]
  have hsumB_eq : (∑' t : T₀, termB t) = u * v * genFunc₀Coeff N a r u v w q := by
    rw [genFunc₀Coeff_def, ← tsum_mul_left]
    let fB : T₀ → T₀ := fun t ↦ ⟨(t.1.1 + 1, t.1.2.1, t.1.2.2),
      by dsimp only; have := t.2.1; omega, t.2.2.1, t.2.2.2⟩
    have hfB_inj : Function.Injective fB := by
      intro x y hxy
      have hv1 := congrArg (fun p : T₀ ↦ p.1) hxy
      simp only [fB, Prod.mk.injEq] at hv1
      apply Subtype.ext; ext <;> omega
    have hfB_supp : Function.support termB ⊆ Set.range fB := by
      intro t ht
      rw [Function.mem_support] at ht
      by_contra hnr
      apply ht
      have hge : t.1.1 ≤ t.1.2.1 + t.1.2.2 := by
        by_contra hlt
        exact hnr ⟨⟨(t.1.1 - 1, t.1.2.1, t.1.2.2), by dsimp only; omega, t.2.2.1, t.2.2.2⟩,
          Subtype.ext (by ext <;> simp [fB]; omega)⟩
      have hempty : admissibleIndexSet (t.1.1 - 1) t.1.2.1 t.1.2.2 = ∅ := by
        ext l; simp only [mem_admissibleIndexSet, notMem_empty, iff_false]
        rintro ⟨ha, hw', hd', hh'⟩
        have := indexDepth_add_indexHeight_le_indexWeight ha.isIndex; omega
      simp [termB, hempty]
    rw [← Function.Injective.tsum_eq hfB_inj hfB_supp]
    refine tsum_congr fun t ↦ ?_
    have h1 : t.1.1 + 1 - 1 = t.1.1 := Nat.add_sub_cancel _ 1
    have h2 : t.1.1 + 1 - t.1.2.1 - t.1.2.2 = (t.1.1 - t.1.2.1 - t.1.2.2) + 1 := by
      have := t.2.1; omega
    simp only [fB, termB, h1, h2, pow_succ]; ring
  have hsumA : Summable termA := by
    let f : T₀ → T := fun t ↦
      ⟨(t.1.1 - 1, t.1.2.1, t.1.2.2 - 1), by dsimp only; have := t.2.1; have := t.2.2.1; omega,
        by dsimp only; have := t.2.2.2; omega⟩
    have hfinj : Function.Injective f := by
      intro x y hxy
      have hv1 := congrArg (fun p : T ↦ p.1) hxy
      simp only [f, Prod.mk.injEq] at hv1
      apply Subtype.ext; ext
      · have := x.2.1; have := x.2.2.1; have := y.2.1; have := y.2.2.1; omega
      · exact hv1.2.1
      · have := x.2.2.1; have := y.2.2.1; omega
    have hdiff_sum : Summable (fun t : T ↦
        (∑ idx ∈ indexSet t.1.1 t.1.2.1 t.1.2.2 \ admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2,
          interpTLogShiftCoeff N a r idx q) *
        u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2)) := by
      have hfull := summable_genFuncCoeff_terms ha1 haN hu hv hw q
      have h0 : Summable (fun t : T ↦
          (∑ idx ∈ admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2, interpTLogShiftCoeff N a r idx q) *
            u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2)) := by
        have h := (summable_genFunc₀Coeff_terms ha1 haN hu hv hw q).mul_left (w ^ 2)
        let emb : T₀ → T := fun t ↦ ⟨t.1, t.2.1, t.2.2.2⟩
        have hbij : Function.Injective emb :=
          fun x y hab ↦ Subtype.ext (congrArg (fun p : T ↦ p.1) hab)
        have hsupp : ∀ t : T, t ∉ Set.range emb →
            (∑ idx ∈ admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2, interpTLogShiftCoeff N a r idx q) *
              u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) *
                w ^ (2 * t.1.2.2) = 0 := by
          intro t ht
          have hs0 : t.1.2.2 = 0 := by
            by_contra hne; exact ht ⟨⟨t.1, t.2.1, by omega, t.2.2⟩, Subtype.ext rfl⟩
          have hempty : admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2 = ∅ := by
            ext l; simp only [mem_admissibleIndexSet, notMem_empty, iff_false]
            rintro ⟨ha, _, _, hh⟩; have := ha.one_le_indexHeight; omega
          simp [hempty]
        rw [← Function.Injective.summable_iff hbij hsupp]
        refine h.congr fun t ↦ ?_
        have hpow : w ^ (2 * t.1.2.2) = w ^ 2 * w ^ (2 * t.1.2.2 - 2) := by
          rw [← pow_add, Nat.add_sub_cancel' (by have := t.2.2.1; omega)]
        simp only [Function.comp_apply, emb, hpow]; ring
      refine (hfull.sub h0).congr fun t ↦ ?_
      rw [Finset.sum_sdiff_eq_sub (admissibleIndexSet_subset_indexSet t.1.1 t.1.2.1 t.1.2.2)]
      ring
    refine (hdiff_sum.comp_injective hfinj).congr fun t ↦ ?_
    have h1 : t.1.1 - 1 - t.1.2.1 - (t.1.2.2 - 1) = t.1.1 - t.1.2.1 - t.1.2.2 := by
      have := t.2.1; have := t.2.2.1; omega
    have h2 : t.1.2.1 - (t.1.2.2 - 1) = t.1.2.1 - t.1.2.2 + 1 := by
      have := t.2.2.1; have := t.2.2.2; omega
    have h3 : 2 * (t.1.2.2 - 1) = 2 * t.1.2.2 - 2 := by have := t.2.2.1; omega
    simp only [Function.comp_apply, f, termA, h1, h2, h3]
  have hsumB : Summable termB := by
    have h0 := (summable_genFunc₀Coeff_terms ha1 haN hu hv hw q).mul_left (u * v)
    let g : T₀ → T₀ := fun t ↦ ⟨(t.1.1 + 1, t.1.2.1, t.1.2.2),
      by dsimp only; have := t.2.1; omega, t.2.2.1, t.2.2.2⟩
    have hginj : Function.Injective g := by
      intro x y hxy
      have hv1 := congrArg (fun p : T₀ ↦ p.1) hxy
      simp only [g, Prod.mk.injEq] at hv1
      apply Subtype.ext; ext <;> omega
    have hsupp : ∀ t : T₀, t ∉ Set.range g → termB t = 0 := by
      intro t ht
      have hge : t.1.1 ≤ t.1.2.1 + t.1.2.2 := by
        by_contra hlt
        exact ht ⟨⟨(t.1.1 - 1, t.1.2.1, t.1.2.2), by dsimp only; omega, t.2.2.1, t.2.2.2⟩,
          Subtype.ext (by ext <;> simp [g]; omega)⟩
      have hempty : admissibleIndexSet (t.1.1 - 1) t.1.2.1 t.1.2.2 = ∅ := by
        ext l; simp only [mem_admissibleIndexSet, notMem_empty, iff_false]
        rintro ⟨ha, hw', hd', hh'⟩
        have := indexDepth_add_indexHeight_le_indexWeight ha.isIndex; omega
      simp [termB, hempty]
    rw [← Function.Injective.summable_iff hginj hsupp]
    refine h0.congr fun t ↦ ?_
    have h1 : t.1.1 + 1 - 1 = t.1.1 := Nat.add_sub_cancel _ 1
    have h2 : t.1.1 + 1 - t.1.2.1 - t.1.2.2 = (t.1.1 - t.1.2.1 - t.1.2.2) + 1 := by
      have := t.2.1; omega
    simp only [Function.comp_apply, g, termB, h1, h2, pow_succ]; ring
  rw [← hsumA_eq, ← hsumB_eq, ← hsumA.tsum_add hsumB, genFunc₀Coeff_def, ← tsum_mul_left]
  refine tsum_congr fun t ↦ ?_
  have hrec : ((q * N + a : ℕ) : ℂ) *
      (∑ idx ∈ admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2, interpTLogShiftCoeff N a r idx q) =
      (∑ idx ∈ indexSet (t.1.1 - 1) t.1.2.1 (t.1.2.2 - 1) \
          admissibleIndexSet (t.1.1 - 1) t.1.2.1 (t.1.2.2 - 1),
        interpTLogShiftCoeff N a r idx q) +
      (∑ idx ∈ admissibleIndexSet (t.1.1 - 1) t.1.2.1 t.1.2.2,
        interpTLogShiftCoeff N a r idx q) := by
    rw [Finset.mul_sum]
    have hterm : (∑ idx ∈ admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2,
        ((q * N + a : ℕ) : ℂ) * interpTLogShiftCoeff N a r idx q) =
        ∑ idx ∈ admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2,
          interpTLogShiftCoeff N a r (decHead idx) q := by
      refine Finset.sum_congr rfl fun idx hidx ↦ ?_
      have hadm := (mem_admissibleIndexSet.mp hidx).1
      cases idx with
      | nil => exact (isAdmissible_nil hadm).elim
      | cons k₁ rest =>
        have hk2 := (isAdmissible_cons.mp hadm).1
        have hm : ((q * N + a : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : q * N + a ≠ 0)
        conv_lhs => rw [show k₁ = (k₁ - 1) + 1 by omega]
        rw [interpTLogShiftCoeff_succ_head, decHead_cons]
        field_simp [hm]
    rw [hterm, sum_decHead_admissibleIndexSet t.2.1 t.2.2.1 t.2.2.2
      (fun idx ↦ interpTLogShiftCoeff N a r idx q),
      Finset.sum_sdiff_eq_sub (admissibleIndexSet_subset_indexSet _ _ _)]
    ring
  simp only [termA, termB, pow_succ]
  linear_combination
    u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * v * w ^ (2 * t.1.2.2 - 2) * hrec

/-- Cleared-denominator first coupled ODE for `genFunc₀`, valid on the full polydisk and
for all `‖z‖ < 1` (including `v = 0` and `z = 0`). -/
theorem mul_deriv_genFunc₀_eq {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w z : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r) (hz : ‖z‖ < 1) :
    v * z * deriv (genFunc₀ N a r u v w) z =
      (genFunc N a r u v w z - 1 - w ^ 2 * genFunc₀ N a r u v w z) +
        u * v * genFunc₀ N a r u v w z := by
  rw [(hasDerivAt_genFunc₀ ha1 haN hu hv hw hz).deriv,
    genFunc_eq_one_add_tsum_pow ha1 haN hu hv hw hz,
    genFunc₀_eq_tsum_pow ha1 haN hu hv hw hz.le]
  have hsum_g : Summable (fun q : ℕ ↦ genFuncCoeff N a r u v w q * z ^ (q * N + a)) := by
    set B := ∑' p : ℕ × ℕ × ℕ, (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2.1 * (1 / 2 : ℝ) ^ p.2.2
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left B)).of_norm
    rw [norm_mul, norm_pow]
    exact mul_le_mul (norm_genFuncCoeff_le ha1 haN hu hv hw q)
      (pow_le_pow_of_le_one (norm_nonneg z) hz.le (by nlinarith))
      (by positivity) (tsum_nonneg fun _ ↦ by positivity)
  have hsum_0 : Summable (fun q : ℕ ↦ genFunc₀Coeff N a r u v w q * z ^ (q * N + a)) :=
    Summable.of_norm_bounded (summable_genFunc₀Coeff_norm ha1 haN hu hv hw) fun q ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz.le)
  have hmul_lhs : v * z *
      (∑' q : ℕ, genFunc₀Coeff N a r u v w q * ((q * N + a : ℕ) : ℂ) * z ^ (q * N + a - 1)) =
      ∑' q : ℕ, v * z * (genFunc₀Coeff N a r u v w q * ((q * N + a : ℕ) : ℂ) *
        z ^ (q * N + a - 1)) := tsum_mul_left.symm
  have hmul_w : w ^ 2 * (∑' q : ℕ, genFunc₀Coeff N a r u v w q * z ^ (q * N + a)) =
      ∑' q : ℕ, w ^ 2 * (genFunc₀Coeff N a r u v w q * z ^ (q * N + a)) := tsum_mul_left.symm
  have hmul_uv : u * v * (∑' q : ℕ, genFunc₀Coeff N a r u v w q * z ^ (q * N + a)) =
      ∑' q : ℕ, u * v * (genFunc₀Coeff N a r u v w q * z ^ (q * N + a)) := tsum_mul_left.symm
  rw [add_sub_cancel_left, hmul_lhs, hmul_w, hmul_uv,
    ← hsum_g.tsum_sub (hsum_0.mul_left (w ^ 2)),
    ← (hsum_g.sub (hsum_0.mul_left (w ^ 2))).tsum_add (hsum_0.mul_left (u * v))]
  refine tsum_congr fun q ↦ ?_
  have hzpow : z * z ^ (q * N + a - 1) = z ^ (q * N + a) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hrec := genFunc₀Coeff_recurrence ha1 haN hu hv hw q
  linear_combination z ^ (q * N + a) * hrec +
    v * genFunc₀Coeff N a r u v w q * ((q * N + a : ℕ) : ℂ) * hzpow

/-- First coupled ODE for `genFunc₀` (`main.tex` line 266), for `v ≠ 0` and `z ≠ 0`:
$$\frac{d}{dz} \Phi_0^r(z) = \frac{1}{v z}\left(\Phi^r(z) - 1 - w^2 \Phi_0^r(z)\right)
  + \frac{u}{z} \Phi_0^r(z).$$ -/
theorem deriv_genFunc₀_eq {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w z : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r) (hz : ‖z‖ < 1)
    (hv0 : v ≠ 0) (hz0 : z ≠ 0) :
    deriv (genFunc₀ N a r u v w) z =
      (v * z)⁻¹ * (genFunc N a r u v w z - 1 - w ^ 2 * genFunc₀ N a r u v w z) +
        u / z * genFunc₀ N a r u v w z := by
  have h := mul_deriv_genFunc₀_eq ha1 haN hu hv hw hz
  have hvz : v * z ≠ 0 := mul_ne_zero hv0 hz0
  field_simp [hv0, hz0, hvz]
  linear_combination h

private lemma genFuncCoeff_sub_recurrence {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r) (q : ℕ) :
    ((q * N + a : ℕ) : ℂ) *
        (genFuncCoeff N a r u v w q - w ^ 2 * genFunc₀Coeff N a r u v w q) =
      v + v * r * genFuncCoeff N a r u v w q +
        v * ∑ j ∈ Finset.range q, genFuncCoeff N a r u v w j := by
  let T := {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ t.2.2 ≤ t.2.1}
  let t1 : T := ⟨(1, 1, 0), by simp⟩
  let body : T → ℂ := fun t ↦
    (r * (∑ idx ∈ indexSet t.1.1 t.1.2.1 t.1.2.2, interpTLogShiftCoeff N a r idx q) +
      ∑ j ∈ Finset.range q,
        ∑ idx ∈ indexSet t.1.1 t.1.2.1 t.1.2.2, interpTLogShiftCoeff N a r idx j) *
      u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2 + 1) * w ^ (2 * t.1.2.2)
  have hbody_rew : ∀ t : T, body t =
      v * r * ((∑ idx ∈ indexSet t.1.1 t.1.2.1 t.1.2.2, interpTLogShiftCoeff N a r idx q) *
        u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2)) +
      ∑ j ∈ Finset.range q,
        v * ((∑ idx ∈ indexSet t.1.1 t.1.2.1 t.1.2.2, interpTLogShiftCoeff N a r idx j) *
          u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2)) := by
    intro t
    have hsum : (∑ j ∈ Finset.range q,
        v * ((∑ idx ∈ indexSet t.1.1 t.1.2.1 t.1.2.2, interpTLogShiftCoeff N a r idx j) *
          u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2))) =
        (∑ j ∈ Finset.range q,
          ∑ idx ∈ indexSet t.1.1 t.1.2.1 t.1.2.2, interpTLogShiftCoeff N a r idx j) *
        (v * u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]; simp only [body, pow_succ]; ring
  have hbody_eq : (∑' t : T, body t) =
      v * r * genFuncCoeff N a r u v w q +
        v * ∑ j ∈ Finset.range q, genFuncCoeff N a r u v w j := by
    have h1 := (summable_genFuncCoeff_terms ha1 haN hu hv hw q).mul_left (v * r)
    have h2 : Summable (fun t : T ↦
        ∑ j ∈ Finset.range q,
          v * ((∑ idx ∈ indexSet t.1.1 t.1.2.1 t.1.2.2, interpTLogShiftCoeff N a r idx j) *
            u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2))) :=
      summable_sum fun j _ ↦ (summable_genFuncCoeff_terms ha1 haN hu hv hw j).mul_left v
    rw [show body = _ from funext hbody_rew, h1.tsum_add h2, tsum_mul_left,
      Summable.tsum_finsetSum
        (fun j _ ↦ (summable_genFuncCoeff_terms ha1 haN hu hv hw j).mul_left v)]
    simp_rw [tsum_mul_left]
    rw [← Finset.mul_sum]
    simp only [genFuncCoeff_def]
  rw [add_assoc, ← hbody_eq, genFuncCoeff_sub_sq_mul_genFunc₀Coeff ha1 haN hu hv hw q,
    ← tsum_mul_left]
  have hshift : (∑' t : T, body t) =
      ∑' t : T, (if t = t1 then (0 : ℂ) else
        ((q * N + a : ℕ) : ℂ) *
          ((∑ idx ∈ indexSet t.1.1 t.1.2.1 t.1.2.2 \ admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2,
              interpTLogShiftCoeff N a r idx q) *
            u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2))) := by
    let fS : T → T := fun t ↦ ⟨(t.1.1 + 1, t.1.2.1 + 1, t.1.2.2),
      by dsimp only; have := t.2.1; omega, by dsimp only; have := t.2.2; omega⟩
    have hfS_inj : Function.Injective fS := by
      intro x y hxy
      have hv1 := congrArg (fun p : T ↦ p.1) hxy
      simp only [fS, Prod.mk.injEq] at hv1
      apply Subtype.ext; ext <;> omega
    have hfS_supp : Function.support (fun t : T ↦
        if t = t1 then (0 : ℂ) else
          ((q * N + a : ℕ) : ℂ) *
            ((∑ idx ∈ indexSet t.1.1 t.1.2.1 t.1.2.2 \ admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2,
                interpTLogShiftCoeff N a r idx q) *
              u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2))) ⊆
        Set.range fS := by
      intro t ht
      rw [Function.mem_support] at ht
      by_contra hnr
      apply ht
      by_cases hne1 : t = t1
      · simp [hne1]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hne1 h).elim)]
        have hnot : ¬(2 ≤ t.1.2.1 ∧ t.1.2.2 < t.1.2.1) := by
          rintro ⟨hn2, hsn⟩
          let t' : T := ⟨(t.1.1 - 1, t.1.2.1 - 1, t.1.2.2),
            by dsimp only; have := t.2.1; omega, by dsimp only; omega⟩
          exact hnr ⟨t', Subtype.ext (by ext <;> simp [fS, t'] <;> omega)⟩
        by_cases hn2 : 2 ≤ t.1.2.1
        · have heq : t.1.2.2 = t.1.2.1 := by have := t.2.2; omega
          have hsub : indexSet t.1.1 t.1.2.1 t.1.2.2 \
              admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2 = ∅ := by
            rw [heq, admissibleIndexSet_eq_indexSet_of_height_eq_depth (by omega),
              Finset.sdiff_self]
          simp [hsub]
        · have hn01 : t.1.2.1 = 0 ∨ t.1.2.1 = 1 := by omega
          rcases hn01 with hn0 | hn1
          · have hzero : (∑ idx ∈ indexSet t.1.1 t.1.2.1 t.1.2.2 \
                admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2,
                  interpTLogShiftCoeff N a r idx q) = 0 := by
              apply Finset.sum_eq_zero; intro idx hidx
              rw [Finset.mem_sdiff, mem_indexSet] at hidx
              have hd := hidx.1.2.2.1; rw [hn0, indexDepth_def] at hd
              rw [List.eq_nil_of_length_eq_zero hd, interpTLogShiftCoeff_nil]
            simp [hzero]
          · have hzero : (∑ idx ∈ indexSet t.1.1 t.1.2.1 t.1.2.2 \
                admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2,
                  interpTLogShiftCoeff N a r idx q) = 0 := by
              apply Finset.sum_eq_zero; intro idx hidx
              rw [Finset.mem_sdiff, mem_indexSet, mem_admissibleIndexSet] at hidx
              rcases hidx with ⟨⟨hi, hw', hd', hh'⟩, hna⟩
              cases idx with
              | nil => simp [indexDepth_def] at hd'; omega
              | cons k₁ rest =>
                have hrest : rest = [] := by
                  rw [indexDepth_def, List.length_cons] at hd'
                  exact List.eq_nil_of_length_eq_zero (by omega)
                subst hrest
                have hk1 : k₁ = 1 := by
                  rw [isIndex_cons] at hi
                  by_contra hne
                  exact hna ⟨isAdmissible_cons.mpr ⟨by omega, isIndex_nil⟩, hw', hd', hh'⟩
                subst hk1
                simp only [indexWeight_cons, indexWeight_nil, indexHeight_cons,
                  indexHeight_nil] at hw' hh'
                exfalso; apply hne1; apply Subtype.ext; ext <;> simp [t1] <;> omega
            simp [hzero]
    rw [← Function.Injective.tsum_eq hfS_inj hfS_supp]
    refine tsum_congr fun t ↦ ?_
    by_cases hn0 : t.1.2.1 = 0
    · have hzero : ∀ j : ℕ, (∑ idx ∈ indexSet t.1.1 t.1.2.1 t.1.2.2,
          interpTLogShiftCoeff N a r idx j) = 0 := fun j ↦ by
        apply Finset.sum_eq_zero; intro idx hidx
        have hd := (mem_indexSet.mp hidx).2.2.1
        rw [hn0, indexDepth_def] at hd
        rw [List.eq_nil_of_length_eq_zero hd, interpTLogShiftCoeff_nil]
      have hbody0 : body t = 0 := by simp [body, hzero]
      rw [hbody0]
      by_cases heq1 : fS t = t1
      · simp [heq1]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (heq1 h).elim)]
        have hs0 : t.1.2.2 = 0 := by have := t.2.2; omega
        have hk0 : t.1.1 ≠ 0 := by
          intro h; apply heq1; apply Subtype.ext; ext <;> simp [fS, t1, h, hn0, hs0]
        have hempty : indexSet (t.1.1 + 1) (t.1.2.1 + 1) t.1.2.2 \
            admissibleIndexSet (t.1.1 + 1) (t.1.2.1 + 1) t.1.2.2 = ∅ := by
          ext l; simp only [Finset.mem_sdiff, mem_indexSet, mem_admissibleIndexSet, notMem_empty,
            iff_false]
          rintro ⟨⟨hi, hw', hd', hh'⟩, hna⟩
          cases l with
          | nil => simp [indexDepth_def] at hd'
          | cons k₁ rest =>
            have hrest : rest = [] := by
              rw [indexDepth_def, List.length_cons, hn0] at hd'
              exact List.eq_nil_of_length_eq_zero (by omega)
            subst hrest
            simp only [indexWeight_cons, indexWeight_nil] at hw'
            exact hna ⟨isAdmissible_cons.mpr ⟨by omega, isIndex_nil⟩,
              by simp [indexWeight_cons]; omega, hd', hh'⟩
        simp [fS, hempty]
    · have hne1 : fS t ≠ t1 := by
        intro h
        have h21 : t.1.2.1 + 1 = 1 := congrArg (fun p : T ↦ p.1.2.1) h
        omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (hne1 h).elim)]
      have hrec : ((q * N + a : ℕ) : ℂ) *
          (∑ idx ∈ indexSet (t.1.1 + 1) (t.1.2.1 + 1) t.1.2.2 \
              admissibleIndexSet (t.1.1 + 1) (t.1.2.1 + 1) t.1.2.2,
            interpTLogShiftCoeff N a r idx q) =
          r * (∑ idx ∈ indexSet t.1.1 t.1.2.1 t.1.2.2, interpTLogShiftCoeff N a r idx q) +
          ∑ j ∈ Finset.range q,
            ∑ idx ∈ indexSet t.1.1 t.1.2.1 t.1.2.2, interpTLogShiftCoeff N a r idx j := by
        rw [sdiff_indexSet_eq_image_one_cons (by have := t.2.1; omega)
          (by have := t.2.2; omega) (by omega),
          Nat.add_sub_cancel, Nat.add_sub_cancel,
          Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2), Finset.mul_sum,
          Finset.mul_sum, Finset.sum_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun idx hidx ↦ ?_
        rcases mem_indexSet.mp hidx with ⟨_, _, hd, _⟩
        cases idx with
        | nil => simp [indexDepth_def] at hd; exact (hn0 hd.symm).elim
        | cons k₂ rest => exact interpTLogShiftCoeff_one_cons ha1 r k₂ rest q
      have hsub1 : t.1.1 + 1 - (t.1.2.1 + 1) - t.1.2.2 = t.1.1 - t.1.2.1 - t.1.2.2 := by omega
      have hsub2 : t.1.2.1 + 1 - t.1.2.2 = t.1.2.1 - t.1.2.2 + 1 := by
        have := t.2.2; omega
      simp only [fS, body, hsub1, hsub2]
      rw [← hrec]; ring
  let term : T → ℂ := fun t ↦
    ((q * N + a : ℕ) : ℂ) *
      ((∑ idx ∈ indexSet t.1.1 t.1.2.1 t.1.2.2 \ admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2,
          interpTLogShiftCoeff N a r idx q) *
        u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2))
  have hv_eq : v = ∑' t : T, (if t = t1 then term t else 0) := by
    rw [tsum_ite_eq]
    have hset : indexSet 1 1 0 = {[1]} := by
      ext l; simp only [mem_indexSet, mem_singleton]
      constructor
      · rintro ⟨hi, hw', hd', _⟩
        cases l with
        | nil => simp [indexDepth_def] at hd'
        | cons k₁ rest =>
          have hrest : rest = [] := by
            rw [indexDepth_def, List.length_cons] at hd'
            exact List.eq_nil_of_length_eq_zero (by omega)
          subst hrest; simp only [indexWeight_cons, indexWeight_nil] at hw'
          exact congrArg (· :: []) (by omega)
      · rintro rfl; simp [indexWeight_def, indexDepth_def, indexHeight_def]
    have hadm : admissibleIndexSet 1 1 0 = ∅ := by
      ext l; simp only [mem_admissibleIndexSet, notMem_empty, iff_false]
      rintro ⟨ha, _, _, hh'⟩; have := ha.one_le_indexHeight; omega
    have hm : ((q * N + a : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : q * N + a ≠ 0)
    simp only [term, t1, hset, hadm, sdiff_empty, Finset.sum_singleton,
      interpTLogShiftCoeff_singleton, tLogShiftCoeff_singleton, pow_one, Nat.sub_self,
      Nat.sub_zero, pow_zero, mul_one, mul_zero, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast]
    field_simp [hm]
  have hite_sum : Summable (fun t : T ↦ if t = t1 then term t else 0) :=
    ((hasSum_ite_eq t1 (term t1)).summable).congr fun t ↦ by
      by_cases ht : t = t1
      · subst ht; simp
      · simp [ht]
  have hrest_sum : Summable (fun t : T ↦ if t = t1 then (0 : ℂ) else term t) := by
    have hfull := summable_genFuncCoeff_terms ha1 haN hu hv hw q
    have h0 : Summable (fun t : T ↦
        (∑ idx ∈ admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2, interpTLogShiftCoeff N a r idx q) *
          u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2)) := by
      let T₀ := {t : ℕ × ℕ × ℕ // t.2.1 + t.2.2 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ t.2.2 ≤ t.2.1}
      have h := (summable_genFunc₀Coeff_terms ha1 haN hu hv hw q).mul_left (w ^ 2)
      let emb : T₀ → T := fun t ↦ ⟨t.1, t.2.1, t.2.2.2⟩
      have hbij : Function.Injective emb :=
        fun x y hab ↦ Subtype.ext (congrArg (fun p : T ↦ p.1) hab)
      have hsupp : ∀ t : T, t ∉ Set.range emb →
          (∑ idx ∈ admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2, interpTLogShiftCoeff N a r idx q) *
            u ^ (t.1.1 - t.1.2.1 - t.1.2.2) * v ^ (t.1.2.1 - t.1.2.2) * w ^ (2 * t.1.2.2) = 0 := by
        intro t ht
        have hs0 : t.1.2.2 = 0 := by
          by_contra hne; exact ht ⟨⟨t.1, t.2.1, by omega, t.2.2⟩, Subtype.ext rfl⟩
        have hempty : admissibleIndexSet t.1.1 t.1.2.1 t.1.2.2 = ∅ := by
          ext l; simp only [mem_admissibleIndexSet, notMem_empty, iff_false]
          rintro ⟨ha, _, _, hh⟩; have := ha.one_le_indexHeight; omega
        simp [hempty]
      rw [← Function.Injective.summable_iff hbij hsupp]
      refine h.congr fun t ↦ ?_
      have hpow : w ^ (2 * t.1.2.2) = w ^ 2 * w ^ (2 * t.1.2.2 - 2) := by
        rw [← pow_add, Nat.add_sub_cancel' (by have := t.2.2.1; omega)]
      simp only [Function.comp_apply, emb, hpow]; ring
    have hdiff : Summable term := by
      refine ((hfull.sub h0).mul_left ((q * N + a : ℕ) : ℂ)).congr fun t ↦ ?_
      simp only [term,
        Finset.sum_sdiff_eq_sub (admissibleIndexSet_subset_indexSet t.1.1 t.1.2.1 t.1.2.2)]
      ring
    refine (hdiff.sub hite_sum).congr fun t ↦ ?_
    by_cases ht : t = t1 <;> simp [ht]
  calc ∑' t : T, term t
      = ∑' t : T, ((if t = t1 then term t else 0) + (if t = t1 then (0 : ℂ) else term t)) :=
        tsum_congr fun t ↦ by split_ifs <;> ring
    _ = (∑' t : T, if t = t1 then term t else 0) +
          ∑' t : T, if t = t1 then (0 : ℂ) else term t := hite_sum.tsum_add hrest_sum
    _ = v + ∑' t : T, body t := by rw [← hv_eq, ← hshift]

/-- Second coupled ODE (`main.tex` line 267), for `‖z‖ < 1` and `z ≠ 0`:
$$\frac{d}{dz}\left(\Phi^r(z) - w^2 \Phi_0^r(z)\right) =
  v \left(\frac{r}{z} + \frac{z^{N-1}}{1 - z^N}\right)\left(\Phi^r(z) - 1\right)
  + \frac{v z^{a-1}}{1 - z^N}.$$ -/
theorem deriv_genFunc_sub_sq_mul_genFunc₀_eq {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {r u v w z : ℂ} (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r)
    (hw : ‖w‖ < genRadius r) (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    deriv (fun y ↦ genFunc N a r u v w y - w ^ 2 * genFunc₀ N a r u v w y) z =
      v * (r / z + z ^ (N - 1) / (1 - z ^ N)) * (genFunc N a r u v w z - 1) +
        v * z ^ (a - 1) / (1 - z ^ N) := by
  have hd1 := hasDerivAt_genFunc ha1 haN hu hv hw hz
  have hd0 := (hasDerivAt_genFunc₀ ha1 haN hu hv hw hz).const_mul (w ^ 2)
  have hdsub : HasDerivAt (fun y ↦ genFunc N a r u v w y - w ^ 2 * genFunc₀ N a r u v w y)
      ((∑' q : ℕ, genFuncCoeff N a r u v w q * ((q * N + a : ℕ) : ℂ) * z ^ (q * N + a - 1)) -
        w ^ 2 * ∑' q : ℕ, genFunc₀Coeff N a r u v w q * ((q * N + a : ℕ) : ℂ) *
          z ^ (q * N + a - 1)) z :=
    hd1.sub hd0
  rw [hdsub.deriv]
  set B := ∑' p : ℕ × ℕ × ℕ, (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2.1 * (1 / 2 : ℝ) ^ p.2.2
  have hB : 0 ≤ B := tsum_nonneg fun _ ↦ by positivity
  have hbd_g : ∀ q : ℕ, ‖genFuncCoeff N a r u v w q‖ ≤ B :=
    fun q ↦ norm_genFuncCoeff_le ha1 haN hu hv hw q
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hzp_bd : ∀ q : ℕ, ‖z‖ ^ (q * N + a - 1) ≤ ‖z‖⁻¹ * ‖z‖ ^ q := fun q ↦ by
    have h1 : ‖z‖ ^ (q * N + a) ≤ ‖z‖ ^ q :=
      pow_le_pow_of_le_one (norm_nonneg z) hz.le (by nlinarith)
    rw [show q * N + a = (q * N + a - 1) + 1 by omega, pow_succ'] at h1
    calc ‖z‖ ^ (q * N + a - 1) = ‖z‖⁻¹ * (‖z‖ * ‖z‖ ^ (q * N + a - 1)) := by
          field_simp [hzpos.ne']
      _ ≤ ‖z‖⁻¹ * ‖z‖ ^ q := by gcongr
  have hsum_d1 : Summable (fun q : ℕ ↦
      genFuncCoeff N a r u v w q * ((q * N + a : ℕ) : ℂ) * z ^ (q * N + a - 1)) := by
    refine Summable.of_norm_bounded
      ((summable_succ_pow_mul_geom 1 hzpos hz).mul_left
        (B * ((N + a : ℕ) : ℝ) * ‖z‖⁻¹)) fun q ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    have hem : ((q * N + a : ℕ) : ℝ) ≤ (q + 1 : ℝ) * ((N + a : ℕ) : ℝ) := by
      exact_mod_cast (by nlinarith : q * N + a ≤ (q + 1) * (N + a))
    calc ‖genFuncCoeff N a r u v w q‖ * ((q * N + a : ℕ) : ℝ) * ‖z‖ ^ (q * N + a - 1)
        ≤ B * ((q + 1 : ℝ) * ((N + a : ℕ) : ℝ)) * (‖z‖⁻¹ * ‖z‖ ^ q) := by
          gcongr
          · exact hbd_g q
          · exact hzp_bd q
      _ = B * ((N + a : ℕ) : ℝ) * ‖z‖⁻¹ * ((q + 1 : ℝ) ^ 1 * ‖z‖ ^ q) := by rw [pow_one]; ring
  have hsum_d0 : Summable (fun q : ℕ ↦
      w ^ 2 * (genFunc₀Coeff N a r u v w q * ((q * N + a : ℕ) : ℂ) * z ^ (q * N + a - 1))) := by
    set B0 := ∑' q : ℕ, ‖genFunc₀Coeff N a r u v w q‖
    have hsum0 := summable_genFunc₀Coeff_norm ha1 haN hu hv hw
    refine Summable.of_norm_bounded
      ((summable_succ_pow_mul_geom 1 hzpos hz).mul_left
        (‖w‖ ^ 2 * B0 * ((N + a : ℕ) : ℝ) * ‖z‖⁻¹)) fun q ↦ ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
    have hem : ((q * N + a : ℕ) : ℝ) ≤ (q + 1 : ℝ) * ((N + a : ℕ) : ℝ) := by
      exact_mod_cast (by nlinarith : q * N + a ≤ (q + 1) * (N + a))
    have hc0 : ‖genFunc₀Coeff N a r u v w q‖ ≤ B0 :=
      hsum0.le_tsum q (fun _ _ ↦ norm_nonneg _)
    calc ‖w‖ ^ 2 * (‖genFunc₀Coeff N a r u v w q‖ * ((q * N + a : ℕ) : ℝ) *
            ‖z‖ ^ (q * N + a - 1))
        ≤ ‖w‖ ^ 2 * (B0 * ((q + 1 : ℝ) * ((N + a : ℕ) : ℝ)) * (‖z‖⁻¹ * ‖z‖ ^ q)) := by
          gcongr; exact hzp_bd q
      _ = ‖w‖ ^ 2 * B0 * ((N + a : ℕ) : ℝ) * ‖z‖⁻¹ * ((q + 1 : ℝ) ^ 1 * ‖z‖ ^ q) := by
          rw [pow_one]; ring
  have hmul_w : w ^ 2 * (∑' q : ℕ, genFunc₀Coeff N a r u v w q * ((q * N + a : ℕ) : ℂ) *
        z ^ (q * N + a - 1)) =
      ∑' q : ℕ, w ^ 2 * (genFunc₀Coeff N a r u v w q * ((q * N + a : ℕ) : ℂ) *
        z ^ (q * N + a - 1)) := tsum_mul_left.symm
  rw [hmul_w, ← hsum_d1.tsum_sub hsum_d0]
  have hsum_v : Summable (fun q : ℕ ↦ v * z ^ (q * N + a - 1)) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (‖v‖ * ‖z‖⁻¹)) fun q ↦ ?_
    rw [norm_mul, norm_pow]
    calc ‖v‖ * ‖z‖ ^ (q * N + a - 1) ≤ ‖v‖ * (‖z‖⁻¹ * ‖z‖ ^ q) := by gcongr; exact hzp_bd q
      _ = ‖v‖ * ‖z‖⁻¹ * ‖z‖ ^ q := by ring
  have hsum_vr : Summable (fun q : ℕ ↦
      v * r * genFuncCoeff N a r u v w q * z ^ (q * N + a - 1)) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left
        (‖v * r‖ * B * ‖z‖⁻¹)) fun q ↦ ?_
    rw [norm_mul, norm_mul, norm_pow]
    calc ‖v * r‖ * ‖genFuncCoeff N a r u v w q‖ * ‖z‖ ^ (q * N + a - 1)
        ≤ ‖v * r‖ * B * (‖z‖⁻¹ * ‖z‖ ^ q) := by
          gcongr
          · exact hbd_g q
          · exact hzp_bd q
      _ = ‖v * r‖ * B * ‖z‖⁻¹ * ‖z‖ ^ q := by ring
  have hsum_tail : Summable (fun q : ℕ ↦
      v * (∑ j ∈ Finset.range q, genFuncCoeff N a r u v w j) * z ^ (q * N + a - 1)) := by
    refine Summable.of_norm_bounded
      ((summable_succ_pow_mul_geom 1 hzpos hz).mul_left (‖v‖ * B * ‖z‖⁻¹)) fun q ↦ ?_
    rw [norm_mul, norm_mul, norm_pow]
    have hfin : ‖∑ j ∈ Finset.range q, genFuncCoeff N a r u v w j‖ ≤ (q + 1 : ℝ) * B := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j ∈ Finset.range q, ‖genFuncCoeff N a r u v w j‖
          ≤ ∑ _j ∈ Finset.range q, B := Finset.sum_le_sum fun j _ ↦ hbd_g j
        _ = (q : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (q + 1 : ℝ) * B := by gcongr; linarith
    calc ‖v‖ * ‖∑ j ∈ Finset.range q, genFuncCoeff N a r u v w j‖ * ‖z‖ ^ (q * N + a - 1)
        ≤ ‖v‖ * ((q + 1 : ℝ) * B) * (‖z‖⁻¹ * ‖z‖ ^ q) := by gcongr; exact hzp_bd q
      _ = ‖v‖ * B * ‖z‖⁻¹ * ((q + 1 : ℝ) ^ 1 * ‖z‖ ^ q) := by rw [pow_one]; ring
  have htsum_eq : (∑' q : ℕ,
      (genFuncCoeff N a r u v w q * ((q * N + a : ℕ) : ℂ) * z ^ (q * N + a - 1) -
        w ^ 2 * (genFunc₀Coeff N a r u v w q * ((q * N + a : ℕ) : ℂ) * z ^ (q * N + a - 1)))) =
      (∑' q : ℕ, v * z ^ (q * N + a - 1)) +
      (∑' q : ℕ, v * r * genFuncCoeff N a r u v w q * z ^ (q * N + a - 1)) +
      (∑' q : ℕ, v * (∑ j ∈ Finset.range q, genFuncCoeff N a r u v w j) * z ^ (q * N + a - 1)) := by
    rw [← hsum_v.tsum_add hsum_vr, ← (hsum_v.add hsum_vr).tsum_add hsum_tail]
    refine tsum_congr fun q ↦ ?_
    have hrec := genFuncCoeff_sub_recurrence ha1 haN hu hv hw q
    linear_combination z ^ (q * N + a - 1) * hrec
  rw [htsum_eq, tsum_mul_left, tsum_pow_shift_sub_one ha1 haN hz]
  have hterm2 : (∑' q : ℕ, v * r * genFuncCoeff N a r u v w q * z ^ (q * N + a - 1)) =
      v * (r / z) * (genFunc N a r u v w z - 1) := by
    rw [genFunc_eq_one_add_tsum_pow ha1 haN hu hv hw hz, add_sub_cancel_left, ← tsum_mul_left]
    refine tsum_congr fun q ↦ ?_
    have hzpow : z ^ (q * N + a) = z * z ^ (q * N + a - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hzpow]; field_simp [hz0]
  have hterm3 : (∑' q : ℕ,
      v * (∑ j ∈ Finset.range q, genFuncCoeff N a r u v w j) * z ^ (q * N + a - 1)) =
      v * (z ^ (N - 1) / (1 - z ^ N)) * (genFunc N a r u v w z - 1) := by
    simp_rw [mul_assoc]
    rw [tsum_mul_left, tsum_sum_range_mul_pow_shift ha1 haN hB hbd_g hz,
      genFunc_eq_one_add_tsum_pow ha1 haN hu hv hw hz, add_sub_cancel_left]
  rw [hterm2, hterm3]; ring

/-! ### 5. Proposition 2.2: Second-Order Differential Equation for $\Phi_0^r(z)$ -/

private lemma eq_at_zero_of_continuousAt {F G : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : ContinuousAt F 0) (hG : ContinuousAt G 0)
    (heq : ∀ x : ℂ, ‖x‖ < ρ → x ≠ 0 → F x = G x) : F 0 = G 0 := by
  let seq : ℕ → ℂ := fun n ↦ ((ρ / (n + 2 : ℝ) : ℝ) : ℂ)
  have htend : Tendsto seq atTop (𝓝 0) := by
    have hreal : Tendsto (fun n : ℕ ↦ ρ / (n + 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcomp : Tendsto (fun n : ℕ ↦ ((ρ / (n + 2 : ℝ) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    simpa only [Complex.ofReal_zero] using hcomp
  have hFeq : F ∘ seq = G ∘ seq := by
    funext n
    have hpos : 0 < ρ / (n + 2 : ℝ) := by positivity
    have hlt : ρ / (n + 2 : ℝ) < ρ := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    refine heq (seq n) ?_ ?_
    · simpa only [seq, Complex.norm_real, Real.norm_of_nonneg hpos.le] using hlt
    · exact Complex.ofReal_ne_zero.mpr hpos.ne'
  exact tendsto_nhds_unique (hF.tendsto.comp htend) (hFeq ▸ hG.tendsto.comp htend)

private lemma proposition_2_2_ne_zero {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w z : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r) (hz : ‖z‖ < 1)
    (hv0 : v ≠ 0) (hz0 : z ≠ 0) :
    z ^ 2 * (1 - z ^ N) * deriv (deriv (genFunc₀ N a r u v w)) z +
      z * ((1 - u) * (1 - z ^ N) - v * (r + (1 - r) * z ^ N)) *
        deriv (genFunc₀ N a r u v w) z +
      (r + (1 - r) * z ^ N) * (u * v - w ^ 2) * genFunc₀ N a r u v w z = z ^ a := by
  set Φ := genFunc N a r u v w
  set Φ₀ := genFunc₀ N a r u v w
  have h1 : ∀ y : ℂ, ‖y‖ < 1 →
      Φ y - w ^ 2 * Φ₀ y = v * y * deriv Φ₀ y - u * v * Φ₀ y + 1 := fun y hy ↦ by
    have hode := mul_deriv_genFunc₀_eq ha1 haN hu hv hw hy
    linear_combination -hode
  have hdiff_rhs : HasDerivAt (fun y ↦ v * y * deriv Φ₀ y - u * v * Φ₀ y + 1)
      (v * deriv Φ₀ z + v * z * deriv (deriv Φ₀) z - u * v * deriv Φ₀ z) z := by
    have hvy : HasDerivAt (fun y : ℂ ↦ v * y) v z := by
      have h := (hasDerivAt_id' z).const_mul v
      rwa [mul_one] at h
    have hd1 : HasDerivAt Φ₀ (deriv Φ₀ z) z :=
      (hasDerivAt_genFunc₀ ha1 haN hu hv hw hz).differentiableAt.hasDerivAt
    have hd2 : HasDerivAt (deriv Φ₀) (deriv (deriv Φ₀) z) z :=
      (hasDerivAt_deriv_genFunc₀ ha1 haN hu hv hw hz).differentiableAt.hasDerivAt
    have hcomb := ((hvy.mul hd2).sub (hd1.const_mul (u * v))).add_const (1 : ℂ)
    convert hcomb using 1
  have hderiv_eq : deriv (fun y ↦ Φ y - w ^ 2 * Φ₀ y) z =
      v * deriv Φ₀ z + v * z * deriv (deriv Φ₀) z - u * v * deriv Φ₀ z := by
    have hev : (fun y ↦ Φ y - w ^ 2 * Φ₀ y) =ᶠ[𝓝 z]
        (fun y ↦ v * y * deriv Φ₀ y - u * v * Φ₀ y + 1) := by
      have hzball : z ∈ Metric.ball (0 : ℂ) 1 := by rwa [Metric.mem_ball, dist_zero_right]
      filter_upwards [Metric.isOpen_ball.mem_nhds hzball] with y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      exact h1 y hy
    exact (hdiff_rhs.congr_of_eventuallyEq hev).deriv
  have h2 := deriv_genFunc_sub_sq_mul_genFunc₀_eq ha1 haN hu hv hw hz hz0
  rw [hderiv_eq] at h2
  have hPhi : Φ z - 1 = v * z * deriv Φ₀ z + (w ^ 2 - u * v) * Φ₀ z := by
    have := mul_deriv_genFunc₀_eq ha1 haN hu hv hw hz
    linear_combination -this
  rw [hPhi] at h2
  have h1zN : 1 - z ^ N ≠ 0 := by
    intro h0
    have hnorm : ‖z ^ N‖ = 1 := by rw [show z ^ N = 1 by linear_combination -h0, norm_one]
    rw [norm_pow] at hnorm
    exact (pow_lt_one₀ (norm_nonneg z) hz (by omega)).ne hnorm
  have hfactor : z * (1 - z ^ N) * (r / z + z ^ (N - 1) / (1 - z ^ N)) =
      r + (1 - r) * z ^ N := by
    have hzN : z * z ^ (N - 1) = z ^ N := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    field_simp [hz0, h1zN]
    linear_combination hzN
  have hza : z * (1 - z ^ N) * (z ^ (a - 1) / (1 - z ^ N)) = z ^ a := by
    have hza' : z * z ^ (a - 1) = z ^ a := by rw [← pow_succ', Nat.sub_add_cancel ha1]
    field_simp [h1zN]
    exact hza'
  have hmul : v * (z * (1 - z ^ N) * (deriv Φ₀ z + z * deriv (deriv Φ₀) z - u * deriv Φ₀ z)) =
      v * ((r + (1 - r) * z ^ N) * (v * z * deriv Φ₀ z + (w ^ 2 - u * v) * Φ₀ z) + z ^ a) := by
    calc v * (z * (1 - z ^ N) * (deriv Φ₀ z + z * deriv (deriv Φ₀) z - u * deriv Φ₀ z))
        = z * (1 - z ^ N) *
            (v * deriv Φ₀ z + v * z * deriv (deriv Φ₀) z - u * v * deriv Φ₀ z) := by ring
      _ = z * (1 - z ^ N) *
            (v * (r / z + z ^ (N - 1) / (1 - z ^ N)) *
                (v * z * deriv Φ₀ z + (w ^ 2 - u * v) * Φ₀ z) +
              v * z ^ (a - 1) / (1 - z ^ N)) := by rw [h2]
      _ = v * ((z * (1 - z ^ N) * (r / z + z ^ (N - 1) / (1 - z ^ N))) *
              (v * z * deriv Φ₀ z + (w ^ 2 - u * v) * Φ₀ z) +
            z * (1 - z ^ N) * (z ^ (a - 1) / (1 - z ^ N))) := by ring
      _ = v * ((r + (1 - r) * z ^ N) * (v * z * deriv Φ₀ z + (w ^ 2 - u * v) * Φ₀ z) +
            z ^ a) := by rw [hfactor, hza]
  have hcancel := mul_left_cancel₀ hv0 hmul
  linear_combination hcancel

private lemma proposition_2_2_of_v_ne_zero {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {r u v w z : ℂ} (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r)
    (hw : ‖w‖ < genRadius r) (hz : ‖z‖ < 1) (hv0 : v ≠ 0) :
    z ^ 2 * (1 - z ^ N) * deriv (deriv (genFunc₀ N a r u v w)) z +
      z * ((1 - u) * (1 - z ^ N) - v * (r + (1 - r) * z ^ N)) *
        deriv (genFunc₀ N a r u v w) z +
      (r + (1 - r) * z ^ N) * (u * v - w ^ 2) * genFunc₀ N a r u v w z = z ^ a := by
  by_cases hz0 : z ≠ 0
  · exact proposition_2_2_ne_zero ha1 haN hu hv hw hz hv0 hz0
  · push Not at hz0; subst hz0
    have ha0 : AnalyticOnNhd ℂ (genFunc₀ N a r u v w) (Metric.ball 0 1) :=
      analyticOnNhd_genFunc₀ ha1 haN hu hv hw
    have ha1' : AnalyticOnNhd ℂ (deriv (genFunc₀ N a r u v w)) (Metric.ball 0 1) := ha0.deriv
    have ha2' : AnalyticOnNhd ℂ (deriv (deriv (genFunc₀ N a r u v w))) (Metric.ball 0 1) :=
      ha1'.deriv
    have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
    have hc0 : ContinuousAt (genFunc₀ N a r u v w) 0 := (ha0 0 h0mem).continuousAt
    have hc1 : ContinuousAt (deriv (genFunc₀ N a r u v w)) 0 := (ha1' 0 h0mem).continuousAt
    have hc2 : ContinuousAt (deriv (deriv (genFunc₀ N a r u v w))) 0 := (ha2' 0 h0mem).continuousAt
    refine eq_at_zero_of_continuousAt zero_lt_one ?_ (continuous_pow a).continuousAt
      (fun y hy hy0 ↦ proposition_2_2_ne_zero ha1 haN hu hv hw hy hv0 hy0)
    fun_prop

private lemma continuousOn_genFunc₀Coeff_v {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u w : ℂ}
    (hu : ‖u‖ < genRadius r) (hw : ‖w‖ < genRadius r) (q : ℕ) :
    ContinuousOn (fun v : ℂ ↦ genFunc₀Coeff N a r u v w q) (Metric.ball 0 (genRadius r)) := by
  have heq : (fun v : ℂ ↦ genFunc₀Coeff N a r u v w q) =
      fun v ↦ ∑' p : ℕ × ℕ × ℕ,
        (∑ idx ∈ admissibleIndexSet (genIdx₀Equiv.symm p).1.1 (genIdx₀Equiv.symm p).1.2.1
            (genIdx₀Equiv.symm p).1.2.2, interpTLogShiftCoeff N a r idx q) *
          u ^ ((genIdx₀Equiv.symm p).1.1 - (genIdx₀Equiv.symm p).1.2.1 -
            (genIdx₀Equiv.symm p).1.2.2) *
          v ^ ((genIdx₀Equiv.symm p).1.2.1 - (genIdx₀Equiv.symm p).1.2.2) *
          w ^ (2 * (genIdx₀Equiv.symm p).1.2.2 - 2) := by
    funext v; rw [genFunc₀Coeff_def, ← Equiv.tsum_eq genIdx₀Equiv.symm]
  rw [heq]
  refine continuousOn_tsum (fun p ↦ by fun_prop) (summable_half_triple.mul_left 4)
    (fun p v hv ↦ ?_)
  rw [Metric.mem_ball, dist_zero_right] at hv
  exact genFunc₀Coeff_term_bound ha1 haN hu hv hw p q

private lemma norm_genFunc₀Coeff_le_uniform {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N)
    {r u v w : ℂ} (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r)
    (q : ℕ) :
    ‖genFunc₀Coeff N a r u v w q‖ ≤
      ∑' p : ℕ × ℕ × ℕ, 4 * ((1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2.1 * (1 / 2 : ℝ) ^ p.2.2) := by
  rw [genFunc₀Coeff_def, ← Equiv.tsum_eq genIdx₀Equiv.symm]
  have hsn : Summable (fun p : ℕ × ℕ × ℕ ↦
      ‖(∑ idx ∈ admissibleIndexSet (genIdx₀Equiv.symm p).1.1 (genIdx₀Equiv.symm p).1.2.1
          (genIdx₀Equiv.symm p).1.2.2, interpTLogShiftCoeff N a r idx q) *
        u ^ ((genIdx₀Equiv.symm p).1.1 - (genIdx₀Equiv.symm p).1.2.1 -
          (genIdx₀Equiv.symm p).1.2.2) *
        v ^ ((genIdx₀Equiv.symm p).1.2.1 - (genIdx₀Equiv.symm p).1.2.2) *
        w ^ (2 * (genIdx₀Equiv.symm p).1.2.2 - 2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun p ↦ genFunc₀Coeff_term_bound ha1 haN hu hv hw p q)
      (summable_half_triple.mul_left 4)
  exact (norm_tsum_le_tsum_norm hsn).trans
    (hsn.tsum_le_tsum (fun p ↦ genFunc₀Coeff_term_bound ha1 haN hu hv hw p q)
      (summable_half_triple.mul_left 4))

/-- Proposition 2.2 (Eq. (2.4)): for $1 \le a \le N$, $|u|, |v|, |w| < \mathrm{genRadius}(r)$,
and $|z| < 1$, the admissible generating function $\Phi_0^r(u, v, w; z)$ satisfies
$$z^2 (1 - z^N) (\Phi_0^r)'' + z\big[(1 - u)(1 - z^N) - v(r + (1 - r) z^N)\big](\Phi_0^r)'
  + (r + (1 - r) z^N)(uv - w^2)\Phi_0^r = z^a.$$ -/
theorem proposition_2_2 {N a : ℕ} (ha1 : 1 ≤ a) (haN : a ≤ N) {r u v w z : ℂ}
    (hu : ‖u‖ < genRadius r) (hv : ‖v‖ < genRadius r) (hw : ‖w‖ < genRadius r) (hz : ‖z‖ < 1) :
    z ^ 2 * (1 - z ^ N) * deriv (deriv (genFunc₀ N a r u v w)) z +
      z * ((1 - u) * (1 - z ^ N) - v * (r + (1 - r) * z ^ N)) *
        deriv (genFunc₀ N a r u v w) z +
      (r + (1 - r) * z ^ N) * (u * v - w ^ 2) * genFunc₀ N a r u v w z = z ^ a := by
  by_cases hv0 : v ≠ 0
  · exact proposition_2_2_of_v_ne_zero ha1 haN hu hv hw hz hv0
  · push Not at hv0; subst hv0
    set C := ∑' p : ℕ × ℕ × ℕ,
      4 * ((1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2.1 * (1 / 2 : ℝ) ^ p.2.2)
    have hC : 0 ≤ C := tsum_nonneg fun _ ↦ by positivity
    set ρ : ℝ := (‖z‖ + 1) / 2 with hρ_def
    have hρ0 : 0 < ρ := by rw [hρ_def]; linarith [norm_nonneg z]
    have hρ1 : ρ < 1 := by rw [hρ_def]; linarith
    have hzρ : ‖z‖ ≤ ρ := by rw [hρ_def]; linarith
    have hball_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (genRadius r) :=
      Metric.mem_ball_self (genRadius_pos r)
    have hc0 : ContinuousAt (fun v' ↦ genFunc₀ N a r u v' w z) 0 := by
      have hct : ContinuousOn (fun v' ↦ ∑' q : ℕ, genFunc₀Coeff N a r u v' w q * z ^ (q * N + a))
          (Metric.ball 0 (genRadius r)) :=
        continuousOn_tsum
          (fun q ↦ (continuousOn_genFunc₀Coeff_v ha1 haN hu hw q).mul continuousOn_const)
          ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left C)
          (fun q v' hv' ↦ by
            rw [Metric.mem_ball, dist_zero_right] at hv'
            rw [norm_mul, norm_pow]
            exact mul_le_mul (norm_genFunc₀Coeff_le_uniform ha1 haN hu hv' hw q)
              ((pow_le_pow_left₀ (norm_nonneg z) hzρ _).trans
                (pow_le_pow_of_le_one hρ0.le hρ1.le (by nlinarith)))
              (by positivity) hC)
      refine (hct.continuousAt (Metric.isOpen_ball.mem_nhds hball_mem)).congr ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hball_mem] with v' hv'
      rw [Metric.mem_ball, dist_zero_right] at hv'
      exact (genFunc₀_eq_tsum_pow ha1 haN hu hv' hw hz.le).symm
    have hc1 : ContinuousAt (fun v' ↦ deriv (genFunc₀ N a r u v' w) z) 0 := by
      have hct : ContinuousOn (fun v' ↦ ∑' q : ℕ,
          genFunc₀Coeff N a r u v' w q * ((q * N + a : ℕ) : ℂ) * z ^ (q * N + a - 1))
          (Metric.ball 0 (genRadius r)) :=
        continuousOn_tsum
          (fun q ↦ ((continuousOn_genFunc₀Coeff_v ha1 haN hu hw q).mul
            continuousOn_const).mul continuousOn_const)
          ((summable_succ_pow_mul_geom 1 hρ0 hρ1).mul_left (C * ((N + a : ℕ) : ℝ) * ρ⁻¹))
          (fun q v' hv' ↦ by
            rw [Metric.mem_ball, dist_zero_right] at hv'
            rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
            have hρm : ρ ^ (q * N + a - 1) ≤ ρ⁻¹ * ρ ^ q := by
              have h1 : ρ ^ (q * N + a) ≤ ρ ^ q := pow_le_pow_of_le_one hρ0.le hρ1.le (by nlinarith)
              rw [show q * N + a = (q * N + a - 1) + 1 by omega, pow_succ'] at h1
              calc ρ ^ (q * N + a - 1) = ρ⁻¹ * (ρ * ρ ^ (q * N + a - 1)) := by
                    field_simp [hρ0.ne']
                _ ≤ ρ⁻¹ * ρ ^ q := by gcongr
            have hem : ((q * N + a : ℕ) : ℝ) ≤ (q + 1 : ℝ) * ((N + a : ℕ) : ℝ) := by
              exact_mod_cast (by nlinarith : q * N + a ≤ (q + 1) * (N + a))
            calc ‖genFunc₀Coeff N a r u v' w q‖ * ((q * N + a : ℕ) : ℝ) * ‖z‖ ^ (q * N + a - 1)
                ≤ C * ((q + 1 : ℝ) * ((N + a : ℕ) : ℝ)) * (ρ⁻¹ * ρ ^ q) := by
                  gcongr
                  · exact norm_genFunc₀Coeff_le_uniform ha1 haN hu hv' hw q
                  · exact (pow_le_pow_left₀ (norm_nonneg z) hzρ _).trans hρm
              _ = C * ((N + a : ℕ) : ℝ) * ρ⁻¹ * ((q + 1 : ℝ) ^ 1 * ρ ^ q) := by
                  rw [pow_one]; ring)
      refine (hct.continuousAt (Metric.isOpen_ball.mem_nhds hball_mem)).congr ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hball_mem] with v' hv'
      rw [Metric.mem_ball, dist_zero_right] at hv'
      exact (hasDerivAt_genFunc₀ ha1 haN hu hv' hw hz).deriv.symm
    have hc2 : ContinuousAt (fun v' ↦ deriv (deriv (genFunc₀ N a r u v' w)) z) 0 := by
      have hct : ContinuousOn (fun v' ↦ ∑' q : ℕ,
          genFunc₀Coeff N a r u v' w q * ((q * N + a : ℕ) : ℂ) *
            ((q * N + a - 1 : ℕ) : ℂ) * z ^ (q * N + a - 2))
          (Metric.ball 0 (genRadius r)) :=
        continuousOn_tsum
          (fun q ↦ (((continuousOn_genFunc₀Coeff_v ha1 haN hu hw q).mul
            continuousOn_const).mul continuousOn_const).mul continuousOn_const)
          ((summable_succ_pow_mul_geom 2 hρ0 hρ1).mul_left
            (C * ((N + a : ℕ) : ℝ) ^ 2 * (ρ ^ 2)⁻¹))
          (fun q v' hv' ↦ by
            rw [Metric.mem_ball, dist_zero_right] at hv'
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, norm_pow]
            have hρm : ρ ^ (q * N + a - 2) ≤ (ρ ^ 2)⁻¹ * ρ ^ q := by
              by_cases hge2 : 2 ≤ q * N + a
              · have h1 : ρ ^ (q * N + a) ≤ ρ ^ q :=
                  pow_le_pow_of_le_one hρ0.le hρ1.le (by nlinarith)
                rw [show q * N + a = (q * N + a - 2) + 2 by omega, pow_add] at h1
                calc ρ ^ (q * N + a - 2) = (ρ ^ 2)⁻¹ * (ρ ^ (q * N + a - 2) * ρ ^ 2) := by
                      field_simp [hρ0.ne']
                  _ ≤ (ρ ^ 2)⁻¹ * ρ ^ q := by gcongr
              · have hq0 : q = 0 := by nlinarith
                subst hq0
                have hsub0 : 0 * N + a - 2 = 0 := by omega
                rw [hsub0, pow_zero, mul_one]
                exact (one_le_inv₀ (by positivity)).mpr
                  (pow_le_one₀ hρ0.le hρ1.le)
            have hem : ((q * N + a : ℕ) : ℝ) ≤ (q + 1 : ℝ) * ((N + a : ℕ) : ℝ) := by
              exact_mod_cast (by nlinarith : q * N + a ≤ (q + 1) * (N + a))
            have hem1 : ((q * N + a - 1 : ℕ) : ℝ) ≤ (q + 1 : ℝ) * ((N + a : ℕ) : ℝ) := by
              exact_mod_cast (Nat.sub_le _ 1).trans (by nlinarith : q * N + a ≤ (q + 1) * (N + a))
            calc ‖genFunc₀Coeff N a r u v' w q‖ * ((q * N + a : ℕ) : ℝ) *
                    ((q * N + a - 1 : ℕ) : ℝ) * ‖z‖ ^ (q * N + a - 2)
                ≤ C * ((q + 1 : ℝ) * ((N + a : ℕ) : ℝ)) *
                    ((q + 1 : ℝ) * ((N + a : ℕ) : ℝ)) * ((ρ ^ 2)⁻¹ * ρ ^ q) := by
                  gcongr
                  · exact norm_genFunc₀Coeff_le_uniform ha1 haN hu hv' hw q
                  · exact (pow_le_pow_left₀ (norm_nonneg z) hzρ _).trans hρm
              _ = C * ((N + a : ℕ) : ℝ) ^ 2 * (ρ ^ 2)⁻¹ * ((q + 1 : ℝ) ^ 2 * ρ ^ q) := by ring)
      refine (hct.continuousAt (Metric.isOpen_ball.mem_nhds hball_mem)).congr ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hball_mem] with v' hv'
      rw [Metric.mem_ball, dist_zero_right] at hv'
      exact (hasDerivAt_deriv_genFunc₀ ha1 haN hu hv' hw hz).deriv.symm
    refine eq_at_zero_of_continuousAt (genRadius_pos r) ?_ continuousAt_const
      (fun v' hv' hv'0 ↦ proposition_2_2_of_v_ne_zero ha1 haN hu hv' hw hz hv'0)
    fun_prop

end Papers.arxiv_2504_14599
