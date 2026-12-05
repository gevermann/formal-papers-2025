module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Devank Mishra, Sheerin Kayenat, and Amit K. Verma, "Generalized Non-Standard Finite Difference
Method for Fractional PDEs on Non-Uniform Grids", arXiv:2509.12209 (v1),
https://arxiv.org/abs/2509.12209. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_12209.PDE

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Usero Fractional Taylor Series and Basis Recursions

Formalizes the Usero fractional Taylor basis functions $\Delta_k$, their second-order Taylor
expansions, exact fractional-quadratic reproduction, and the sign discrepancy in Section 2.2 of
Devank Mishra, Sheerin Kayenat, and Amit K. Verma, *Generalized Non-Standard Finite Difference
Method for Fractional PDEs on Non-Uniform Grids* (`arXiv:2509.12209`):

1. **Usero fractional Taylor basis $\Delta_k$ (`+` vs `-`)**:
   `Papers.arxiv_2509_12209.paperDelta` models the printed `+` recursion, while
   `Papers.arxiv_2509_12209.repairedDelta` models the valid `-` recursion
   (`Papers.arxiv_2509_12209.repairedDelta_alpha_one` at $\alpha = 1$).
2. **Second-order fractional Taylor expansions and exactness**:
   `Papers.arxiv_2509_12209.paperFrTS2` and `Papers.arxiv_2509_12209.repairedFrTS2`,
   iterated Caputo derivatives of fractional quadratics
   (`Papers.arxiv_2509_12209.iterCaputoDeriv_one_rpow_comb`,
   `Papers.arxiv_2509_12209.iterCaputoDeriv_two_rpow_comb`), exact reproduction
   `Papers.arxiv_2509_12209.repairedFrTS2_exact_rpow` for $0 < \alpha < 1$, and the
   overshoot/counterexample theorems `Papers.arxiv_2509_12209.erratum2_paperFrTS2_gt_rpow` and
   `Papers.arxiv_2509_12209.erratum2_paperDelta_counterexample`.

## Main declarations

- `Papers.arxiv_2509_12209.paperDelta`, `Papers.arxiv_2509_12209.paperDelta_zero`,
  `Papers.arxiv_2509_12209.paperDelta_succ`, `Papers.arxiv_2509_12209.paperDelta_one`,
  `Papers.arxiv_2509_12209.paperDelta_two`, `Papers.arxiv_2509_12209.paperDelta_at_anchor`
- `Papers.arxiv_2509_12209.repairedDelta`, `Papers.arxiv_2509_12209.repairedDelta_zero`,
  `Papers.arxiv_2509_12209.repairedDelta_succ`, `Papers.arxiv_2509_12209.repairedDelta_one`,
  `Papers.arxiv_2509_12209.repairedDelta_two`,
  `Papers.arxiv_2509_12209.repairedDelta_at_anchor`,
  `Papers.arxiv_2509_12209.repairedDelta_alpha_one`
- `Papers.arxiv_2509_12209.paperFrTS2`, `Papers.arxiv_2509_12209.paperFrTS2_def`,
  `Papers.arxiv_2509_12209.repairedFrTS2`, `Papers.arxiv_2509_12209.repairedFrTS2_def`,
  `Papers.arxiv_2509_12209.iterCaputoDeriv_one_rpow_comb`,
  `Papers.arxiv_2509_12209.iterCaputoDeriv_two_rpow_comb`,
  `Papers.arxiv_2509_12209.repairedFrTS2_exact_rpow`,
  `Papers.arxiv_2509_12209.erratum2_paperFrTS2_gt_rpow`,
  `Papers.arxiv_2509_12209.erratum2_paperDelta_counterexample`

## Source correspondence

- `Devank_Intern_2025.tex`:
  - Sec. 2.2 (L163–181): `Papers.arxiv_2509_12209.paperDelta`,
    `Papers.arxiv_2509_12209.repairedDelta`, `Papers.arxiv_2509_12209.paperFrTS2`,
    `Papers.arxiv_2509_12209.repairedFrTS2`,
    `Papers.arxiv_2509_12209.erratum2_paperDelta_counterexample`.

## Formalization notes

1. Eq. (12) and Eq. (14) (`Devank_Intern_2025.tex`, L170, L180) print `+` instead of `-` before
   the lower-order recursion sum (`Papers.arxiv_2509_12209.erratum2_paperDelta_counterexample`).
-/

public section

namespace Papers.arxiv_2509_12209

open Filter Set
open scoped Topology

/-! ### 1. Usero Fractional Taylor Series and $\Delta_k$ Recursion -/

section FractionalTaylorSeries

/-- Paper-literal Usero fractional Taylor basis function $\Delta_k^{\mathrm{pap}}(x)$ with the
printed `+` sign in the lower-order recursion ($\Delta_0 = 1$). -/
noncomputable def paperDelta : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _, _ => 1
  | k + 1, α, a, x₀, x =>
    (x - a) ^ (((k + 1 : ℕ) : ℝ) * α) - (x₀ - a) ^ (((k + 1 : ℕ) : ℝ) * α) +
      Real.Gamma (((k + 1 : ℕ) : ℝ) * α + 1) *
        ∑ j ∈ (Finset.Ico 1 (k + 1)).attach,
          (x₀ - a) ^ ((j.1 : ℝ) * α) * paperDelta (k + 1 - j.1) α a x₀ x /
            (Real.Gamma ((j.1 : ℝ) * α + 1) * Real.Gamma (((k + 1 - j.1 : ℕ) : ℝ) * α + 1))
termination_by k => k
decreasing_by
  have hj := Finset.mem_Ico.mp j.2
  omega

@[simp, grind =]
theorem paperDelta_zero (α a x₀ x : ℝ) : paperDelta 0 α a x₀ x = 1 := by rw [paperDelta]

/-- Recursive unfolding of `paperDelta` at `k + 1`. -/
theorem paperDelta_succ (k : ℕ) (α a x₀ x : ℝ) :
    paperDelta (k + 1) α a x₀ x =
      (x - a) ^ (((k + 1 : ℕ) : ℝ) * α) - (x₀ - a) ^ (((k + 1 : ℕ) : ℝ) * α) +
        Real.Gamma (((k + 1 : ℕ) : ℝ) * α + 1) *
          ∑ j ∈ Finset.Ico 1 (k + 1),
            (x₀ - a) ^ ((j : ℝ) * α) * paperDelta (k + 1 - j) α a x₀ x /
              (Real.Gamma ((j : ℝ) * α + 1) * Real.Gamma (((k + 1 - j : ℕ) : ℝ) * α + 1)) := by
  conv_lhs => rw [paperDelta]
  rw [Finset.sum_attach (Finset.Ico 1 (k + 1)) fun j ↦
    (x₀ - a) ^ ((j : ℝ) * α) * paperDelta (k + 1 - j) α a x₀ x /
      (Real.Gamma ((j : ℝ) * α + 1) * Real.Gamma (((k + 1 - j : ℕ) : ℝ) * α + 1))]

@[simp, grind =]
theorem paperDelta_one (α a x₀ x : ℝ) : paperDelta 1 α a x₀ x = (x - a) ^ α - (x₀ - a) ^ α := by
  rw [paperDelta_succ 0]; simp

/-- Second-order paper-literal Usero basis function matching the printed `+` coefficient. -/
theorem paperDelta_two (α a x₀ x : ℝ) :
    paperDelta 2 α a x₀ x =
      (x - a) ^ (2 * α) - (x₀ - a) ^ (2 * α) +
        (Real.Gamma (2 * α + 1) / (Real.Gamma (α + 1)) ^ 2) *
          (x₀ - a) ^ α * paperDelta 1 α a x₀ x := by
  rw [paperDelta_succ 1, show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton,
    show (1 + 1 - 1 : ℕ) = 1 by rfl]
  push_cast; simp only [one_mul, div_eq_mul_inv, mul_inv, sq]; ring

private lemma anchor_sum_eq_zero {α : ℝ} (hα : 0 < α) (a : ℝ) (m : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Ico 1 (m + 1), (a - a) ^ ((j : ℝ) * α) * f j /
      (Real.Gamma ((j : ℝ) * α + 1) * Real.Gamma (((m + 1 - j : ℕ) : ℝ) * α + 1)) = 0 := by
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  rw [sub_self, Real.zero_rpow (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hα.ne'),
    zero_mul, zero_div]

/-- At $x_0 = a$, `paperDelta k α a a x` equals $(x - a)^{k\alpha}$ for $\alpha > 0$. -/
theorem paperDelta_at_anchor (k : ℕ) {α : ℝ} (hα : 0 < α) (a x : ℝ) :
    paperDelta k α a a x = (x - a) ^ ((k : ℝ) * α) := by
  cases k with
  | zero => simp
  | succ m =>
    have hm : (((m + 1 : ℕ) : ℝ) * α) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) hα.ne'
    rw [paperDelta_succ, anchor_sum_eq_zero hα a m (fun j ↦ paperDelta (m + 1 - j) α a a x),
      mul_zero, add_zero, sub_self, Real.zero_rpow hm, sub_zero]

/-- Repaired Usero fractional Taylor basis function $\Delta_k(x)$ with the mathematically valid
`-` sign in the lower-order recursion ($\Delta_0 = 1$). -/
noncomputable def repairedDelta : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _, _ => 1
  | k + 1, α, a, x₀, x =>
    (x - a) ^ (((k + 1 : ℕ) : ℝ) * α) - (x₀ - a) ^ (((k + 1 : ℕ) : ℝ) * α) -
      Real.Gamma (((k + 1 : ℕ) : ℝ) * α + 1) *
        ∑ j ∈ (Finset.Ico 1 (k + 1)).attach,
          (x₀ - a) ^ ((j.1 : ℝ) * α) * repairedDelta (k + 1 - j.1) α a x₀ x /
            (Real.Gamma ((j.1 : ℝ) * α + 1) * Real.Gamma (((k + 1 - j.1 : ℕ) : ℝ) * α + 1))
termination_by k => k
decreasing_by
  have hj := Finset.mem_Ico.mp j.2
  omega

@[simp, grind =]
theorem repairedDelta_zero (α a x₀ x : ℝ) : repairedDelta 0 α a x₀ x = 1 := by rw [repairedDelta]

/-- Recursive unfolding of `repairedDelta` at `k + 1`. -/
theorem repairedDelta_succ (k : ℕ) (α a x₀ x : ℝ) :
    repairedDelta (k + 1) α a x₀ x =
      (x - a) ^ (((k + 1 : ℕ) : ℝ) * α) - (x₀ - a) ^ (((k + 1 : ℕ) : ℝ) * α) -
        Real.Gamma (((k + 1 : ℕ) : ℝ) * α + 1) *
          ∑ j ∈ Finset.Ico 1 (k + 1),
            (x₀ - a) ^ ((j : ℝ) * α) * repairedDelta (k + 1 - j) α a x₀ x /
              (Real.Gamma ((j : ℝ) * α + 1) * Real.Gamma (((k + 1 - j : ℕ) : ℝ) * α + 1)) := by
  conv_lhs => rw [repairedDelta]
  rw [Finset.sum_attach (Finset.Ico 1 (k + 1)) fun j ↦
    (x₀ - a) ^ ((j : ℝ) * α) * repairedDelta (k + 1 - j) α a x₀ x /
      (Real.Gamma ((j : ℝ) * α + 1) * Real.Gamma (((k + 1 - j : ℕ) : ℝ) * α + 1))]

@[simp, grind =]
theorem repairedDelta_one (α a x₀ x : ℝ) :
    repairedDelta 1 α a x₀ x = (x - a) ^ α - (x₀ - a) ^ α := by
  rw [repairedDelta_succ 0]; simp

/-- Second-order repaired Usero basis function with `-` before the cross term. -/
theorem repairedDelta_two (α a x₀ x : ℝ) :
    repairedDelta 2 α a x₀ x =
      (x - a) ^ (2 * α) - (x₀ - a) ^ (2 * α) -
        (Real.Gamma (2 * α + 1) / (Real.Gamma (α + 1)) ^ 2) *
          (x₀ - a) ^ α * repairedDelta 1 α a x₀ x := by
  rw [repairedDelta_succ 1, show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton,
    show (1 + 1 - 1 : ℕ) = 1 by rfl]
  push_cast; simp only [one_mul, div_eq_mul_inv, mul_inv, sq]; ring

/-- At $x_0 = a$, `repairedDelta k α a a x` equals $(x - a)^{k\alpha}$ for $\alpha > 0$. -/
theorem repairedDelta_at_anchor (k : ℕ) {α : ℝ} (hα : 0 < α) (a x : ℝ) :
    repairedDelta k α a a x = (x - a) ^ ((k : ℝ) * α) := by
  cases k with
  | zero => simp
  | succ m =>
    have hm : (((m + 1 : ℕ) : ℝ) * α) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) hα.ne'
    rw [repairedDelta_succ, anchor_sum_eq_zero hα a m (fun j ↦ repairedDelta (m + 1 - j) α a a x),
      mul_zero, sub_zero, sub_self, Real.zero_rpow hm, sub_zero]

/-- At $\alpha = 1$, `repairedDelta k 1 a x₀ x` reduces unconditionally to $(x - x_0)^k$. -/
theorem repairedDelta_alpha_one (k : ℕ) (a x₀ x : ℝ) :
    repairedDelta k 1 a x₀ x = (x - x₀) ^ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [repairedDelta_succ]
      simp only [mul_one, Real.rpow_natCast, Real.Gamma_nat_eq_factorial]
      have hsum_eq : ((m + 1).factorial : ℝ) * ∑ j ∈ Finset.Ico 1 (m + 1),
              (x₀ - a) ^ j * repairedDelta (m + 1 - j) 1 a x₀ x /
                ((j.factorial : ℝ) * ((m + 1 - j).factorial : ℝ)) =
            ∑ j ∈ Finset.Ico 1 (m + 1),
              ((m + 1).choose j : ℝ) * (x₀ - a) ^ j * (x - x₀) ^ (m + 1 - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
        have hjm : j < m + 1 := (Finset.mem_Ico.mp hj).2
        rw [ih (m + 1 - j) (by omega)]
        have hch : ((m + 1).choose j : ℝ) * (j.factorial : ℝ) *
            ((m + 1 - j).factorial : ℝ) = ((m + 1).factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ m + 1)
        rw [← hch]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j),
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1 - j))]
      have hbinom : (x - a) ^ (m + 1) = (x - x₀) ^ (m + 1) +
            (∑ j ∈ Finset.Ico 1 (m + 1),
              ((m + 1).choose j : ℝ) * (x₀ - a) ^ j * (x - x₀) ^ (m + 1 - j)) +
            (x₀ - a) ^ (m + 1) := by
        rw [show x - a = (x₀ - a) + (x - x₀) by ring, add_pow, Finset.sum_range_succ,
          Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, mul_one, mul_one,
          Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
        simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
        rw [Finset.sum_congr rfl fun j _ ↦ show (x₀ - a) ^ j * (x - x₀) ^ (m + 1 - j) *
          ((m + 1).choose j : ℝ) = ((m + 1).choose j : ℝ) * (x₀ - a) ^ j *
            (x - x₀) ^ (m + 1 - j) by ring]
      rw [hsum_eq]; linarith

/-- Second-order Usero fractional Taylor expansion using `paperDelta`. -/
@[expose] noncomputable def paperFrTS2 (α a : ℝ) (f : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  f x₀ + iterCaputoDeriv 1 α a f x₀ * (paperDelta 1 α a x₀ x / Real.Gamma (α + 1)) +
    iterCaputoDeriv 2 α a f x₀ * (paperDelta 2 α a x₀ x / Real.Gamma (2 * α + 1))

lemma paperFrTS2_def (α a : ℝ) (f : ℝ → ℝ) (x₀ x : ℝ) :
    paperFrTS2 α a f x₀ x =
      f x₀ + iterCaputoDeriv 1 α a f x₀ * (paperDelta 1 α a x₀ x / Real.Gamma (α + 1)) +
        iterCaputoDeriv 2 α a f x₀ * (paperDelta 2 α a x₀ x / Real.Gamma (2 * α + 1)) := rfl

/-- Second-order Usero fractional Taylor expansion using `repairedDelta`. -/
@[expose] noncomputable def repairedFrTS2 (α a : ℝ) (f : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  f x₀ + iterCaputoDeriv 1 α a f x₀ * (repairedDelta 1 α a x₀ x / Real.Gamma (α + 1)) +
    iterCaputoDeriv 2 α a f x₀ * (repairedDelta 2 α a x₀ x / Real.Gamma (2 * α + 1))

lemma repairedFrTS2_def (α a : ℝ) (f : ℝ → ℝ) (x₀ x : ℝ) :
    repairedFrTS2 α a f x₀ x =
      f x₀ + iterCaputoDeriv 1 α a f x₀ * (repairedDelta 1 α a x₀ x / Real.Gamma (α + 1)) +
        iterCaputoDeriv 2 α a f x₀ * (repairedDelta 2 α a x₀ x / Real.Gamma (2 * α + 1)) := rfl

private lemma riemannLiouvilleIntegrable_sub_rpow {γ a β x : ℝ} (hγ : 0 < γ) (hβ : -1 < β) :
    MeasureTheory.RiemannLiouvilleIntegrable γ a (fun t : ℝ ↦ (t - a) ^ β) x := by
  rcases le_or_gt x a with hle | hlt
  · exact MeasureTheory.riemannLiouvilleIntegrable_of_le hle _
  · rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ |t - a| ^ β * |t - x| ^ (γ - 1)) MeasureTheory.volume a x :=
      TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow hβ (by linarith)
    have hIoo : MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ |t - a| ^ β * |t - x| ^ (γ - 1) / Real.Gamma γ) (Ioo a x) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlt.le).mp hint).div_const _
    refine hIoo.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    have htx : |t - x| = x - t := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ht.2)]
    dsimp only
    rw [abs_of_pos (sub_pos.mpr ht.1), htx, smul_eq_mul]; ring

private lemma caputoDeriv_rpow_comb_eq {α a y : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hay : a < y) (c₀ c₁ c₂ : ℝ) :
    MeasureTheory.caputoDeriv α a
        (fun t : ℝ ↦ c₀ + c₁ * (t - a) ^ α + c₂ * (t - a) ^ (2 * α)) y =
      c₁ * Real.Gamma (α + 1) +
        c₂ * (Real.Gamma (2 * α + 1) / Real.Gamma (α + 1)) * (y - a) ^ α := by
  let f : ℝ → ℝ := fun t ↦ c₀ + c₁ * (t - a) ^ α + c₂ * (t - a) ^ (2 * α)
  have hderiv : ∀ t ∈ Ioo a y,
      deriv f t = (c₁ * α) * (t - a) ^ (α - 1) + (c₂ * (2 * α)) * (t - a) ^ (2 * α - 1) := by
    intro t ht
    have hta : t - a ≠ 0 := (sub_pos.mpr ht.1).ne'
    have h1 := (((hasDerivAt_id' t).sub_const a).rpow_const (p := α) (Or.inl hta)).const_mul c₁
    have h2 :=
      (((hasDerivAt_id' t).sub_const a).rpow_const (p := 2 * α) (Or.inl hta)).const_mul c₂
    have hfeq : (((fun _ ↦ c₀) + fun y ↦ c₁ * (y - a) ^ α) +
        fun y ↦ c₂ * (y - a) ^ (2 * α)) = f := by ext y; simp [f]
    rw [← hfeq, (((hasDerivAt_const t c₀).add h1).add h2).deriv]; ring
  rw [MeasureTheory.caputoDeriv_def]
  have hcongr : MeasureTheory.riemannLiouvilleIntegral (1 - α) a (deriv f) y =
      MeasureTheory.riemannLiouvilleIntegral (1 - α) a
        (((c₁ * α) • fun t : ℝ ↦ (t - a) ^ (α - 1)) +
          ((c₂ * (2 * α)) • fun t : ℝ ↦ (t - a) ^ (2 * α - 1))) y :=
    MeasureTheory.riemannLiouvilleIntegral_congr fun t ht ↦ hderiv t ht
  rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_add
      ((riemannLiouvilleIntegrable_sub_rpow (by linarith) (by linarith)).smul _)
      ((riemannLiouvilleIntegrable_sub_rpow (by linarith) (by linarith)).smul _),
    MeasureTheory.riemannLiouvilleIntegral_const_smul,
    MeasureTheory.riemannLiouvilleIntegral_const_smul,
    MeasureTheory.riemannLiouvilleIntegral_sub_rpow (by linarith) (by linarith) hay,
    MeasureTheory.riemannLiouvilleIntegral_sub_rpow (by linarith) (by linarith) hay]
  simp only [smul_eq_mul]
  rw [show (α - 1 + 1 : ℝ) = α by ring, show (1 - α + (α - 1) + 1 : ℝ) = 1 by ring,
    show (1 - α + (α - 1) : ℝ) = 0 by ring, show (2 * α - 1 + 1 : ℝ) = 2 * α by ring,
    show (1 - α + (2 * α - 1) + 1 : ℝ) = α + 1 by ring,
    show (1 - α + (2 * α - 1) : ℝ) = α by ring, Real.Gamma_one, div_one, Real.rpow_zero, mul_one,
    Real.Gamma_add_one hα0.ne', Real.Gamma_add_one (by positivity : (2 * α : ℝ) ≠ 0)]
  ring

/-- First iterated Caputo derivative of $c_0 + c_1 (t - a)^\alpha + c_2 (t - a)^{2\alpha}$ at
$x_0 > a$ for $0 < \alpha < 1$. -/
theorem iterCaputoDeriv_one_rpow_comb {α a x₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha : a < x₀) (c₀ c₁ c₂ : ℝ) :
    iterCaputoDeriv 1 α a
        (fun t : ℝ ↦ c₀ + c₁ * (t - a) ^ α + c₂ * (t - a) ^ (2 * α)) x₀ =
      c₁ * Real.Gamma (α + 1) +
        c₂ * (Real.Gamma (2 * α + 1) / Real.Gamma (α + 1)) * (x₀ - a) ^ α :=
  caputoDeriv_rpow_comb_eq hα0 hα1 ha c₀ c₁ c₂

/-- Second iterated Caputo derivative of $c_0 + c_1 (t - a)^\alpha + c_2 (t - a)^{2\alpha}$ at
$x_0 > a$ for $0 < \alpha < 1$. -/
theorem iterCaputoDeriv_two_rpow_comb {α a x₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha : a < x₀) (c₀ c₁ c₂ : ℝ) :
    iterCaputoDeriv 2 α a
        (fun t : ℝ ↦ c₀ + c₁ * (t - a) ^ α + c₂ * (t - a) ^ (2 * α)) x₀ =
      c₂ * Real.Gamma (2 * α + 1) := by
  rw [iterCaputoDeriv_succ, ← MeasureTheory.caputoDerivOrder_one]
  have hcongr :
      MeasureTheory.caputoDerivOrder 1 α a
          (iterCaputoDeriv 1 α a (fun t : ℝ ↦ c₀ + c₁ * (t - a) ^ α + c₂ * (t - a) ^ (2 * α)))
          x₀ =
        MeasureTheory.caputoDerivOrder 1 α a
          (fun t : ℝ ↦ c₁ * Real.Gamma (α + 1) +
            (c₂ * (Real.Gamma (2 * α + 1) / Real.Gamma (α + 1))) * (t - a) ^ α +
            0 * (t - a) ^ (2 * α)) x₀ :=
    MeasureTheory.caputoDerivOrder_congr fun t ht ↦ by
      rw [iterCaputoDeriv_one_rpow_comb hα0 hα1 ht.1 c₀ c₁ c₂, zero_mul, add_zero]
  rw [hcongr, MeasureTheory.caputoDerivOrder_one,
    caputoDeriv_rpow_comb_eq hα0 hα1 ha _ _ 0, zero_mul, zero_mul, add_zero]
  field_simp [(Real.Gamma_pos_of_pos (by linarith : 0 < α + 1)).ne']

/-- Exact second-order Usero fractional Taylor reproduction: for $0 < \alpha < 1$ and $a < x_0$,
`repairedFrTS2` reproduces any linear combination
$c_0 + c_1 (t - a)^\alpha + c_2 (t - a)^{2\alpha}$ exactly at every $x \in \mathbb{R}$. -/
theorem repairedFrTS2_exact_rpow {α a x₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha : a < x₀) (c₀ c₁ c₂ x : ℝ) :
    repairedFrTS2 α a (fun t : ℝ ↦ c₀ + c₁ * (t - a) ^ α + c₂ * (t - a) ^ (2 * α)) x₀ x =
      c₀ + c₁ * (x - a) ^ α + c₂ * (x - a) ^ (2 * α) := by
  rw [repairedFrTS2_def, iterCaputoDeriv_one_rpow_comb hα0 hα1 ha,
    iterCaputoDeriv_two_rpow_comb hα0 hα1 ha, repairedDelta_one, repairedDelta_two,
    repairedDelta_one]
  field_simp [(Real.Gamma_pos_of_pos (by linarith : 0 < α + 1)).ne',
    (Real.Gamma_pos_of_pos (by linarith : 0 < 2 * α + 1)).ne']
  ring

/-- Fractional-order counterexample to the paper-literal Usero recursion: for every
$0 < \alpha < 1$ and $a < x_0 < x$, `paperFrTS2` strictly overshoots
$f(x) = (x - a)^{2\alpha}$ and hence fails to be exact on $f(t) = (t - a)^{2\alpha}$. -/
theorem erratum2_paperFrTS2_gt_rpow {α a x₀ x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha : a < x₀) (hx : x₀ < x) :
    (x - a) ^ (2 * α) < paperFrTS2 α a (fun t : ℝ ↦ (t - a) ^ (2 * α)) x₀ x := by
  have hfun : (fun t : ℝ ↦ (t - a) ^ (2 * α)) =
      (fun t : ℝ ↦ 0 + 0 * (t - a) ^ α + 1 * (t - a) ^ (2 * α)) := by ext t; ring
  rw [hfun, paperFrTS2_def, iterCaputoDeriv_one_rpow_comb hα0 hα1 ha,
    iterCaputoDeriv_two_rpow_comb hα0 hα1 ha, paperDelta_one, paperDelta_two, paperDelta_one]
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (2 * α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hident :
      0 + 0 * (x₀ - a) ^ α + 1 * (x₀ - a) ^ (2 * α) +
        (0 * Real.Gamma (α + 1) +
          1 * (Real.Gamma (2 * α + 1) / Real.Gamma (α + 1)) * (x₀ - a) ^ α) *
          (((x - a) ^ α - (x₀ - a) ^ α) / Real.Gamma (α + 1)) +
        1 * Real.Gamma (2 * α + 1) * (((x - a) ^ (2 * α) - (x₀ - a) ^ (2 * α) +
            Real.Gamma (2 * α + 1) / Real.Gamma (α + 1) ^ 2 * (x₀ - a) ^ α *
              ((x - a) ^ α - (x₀ - a) ^ α)) / Real.Gamma (2 * α + 1)) =
        (x - a) ^ (2 * α) + 2 * (Real.Gamma (2 * α + 1) / Real.Gamma (α + 1) ^ 2) *
          (x₀ - a) ^ α * ((x - a) ^ α - (x₀ - a) ^ α) := by
    field_simp [hG1.ne', hG2.ne']; ring
  rw [hident]
  have hx₀a : 0 < x₀ - a := sub_pos.mpr ha
  have hxa : x₀ - a < x - a := sub_lt_sub_right hx a
  have hrpow_lt := Real.strictMonoOn_rpow_Ici_of_exponent_pos hα0 hx₀a.le (hx₀a.le.trans hxa.le) hxa
  have hextra : 0 < 2 * (Real.Gamma (2 * α + 1) / Real.Gamma (α + 1) ^ 2) *
      (x₀ - a) ^ α * ((x - a) ^ α - (x₀ - a) ^ α) :=
    mul_pos (mul_pos (mul_pos two_pos (div_pos hG2 (sq_pos_of_pos hG1)))
      (Real.rpow_pos_of_pos hx₀a α)) (sub_pos.mpr hrpow_lt)
  linarith

/-- Concrete counterexample for the paper-literal Usero recursion (`+` vs `-`):
at $\alpha = 1$, $a = 0$, $x_0 = 1$, $x = 2$, `paperDelta 2 1 0 1 2 = 5` whereas
`repairedDelta 2 1 0 1 2 = 1` (giving $8 \neq 4$ vs $4$ on $t^2$), and at $\alpha = 1/2$ on
`id`, `paperFrTS2 (1 / 2) 0 id 1 2 ≠ id 2` while `repairedFrTS2 (1 / 2) 0 id 1 2 = id 2`. -/
theorem erratum2_paperDelta_counterexample :
    paperDelta 2 1 0 1 2 = 5 ∧ repairedDelta 2 1 0 1 2 = 1 ∧
      ((fun t : ℝ ↦ t ^ 2) 1 + deriv (fun t : ℝ ↦ t ^ 2) 1 * (paperDelta 1 1 0 1 2 / Real.Gamma 2) +
          iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2) 1 * (paperDelta 2 1 0 1 2 / Real.Gamma 3) = 8 ∧
        (8 : ℝ) ≠ (fun t : ℝ ↦ t ^ 2) 2) ∧
      ((fun t : ℝ ↦ t ^ 2) 1 +
          deriv (fun t : ℝ ↦ t ^ 2) 1 * (repairedDelta 1 1 0 1 2 / Real.Gamma 2) +
          iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2) 1 * (repairedDelta 2 1 0 1 2 / Real.Gamma 3) =
        (fun t : ℝ ↦ t ^ 2) 2) ∧
      paperFrTS2 (1 / 2) 0 id 1 2 ≠ id 2 ∧ repairedFrTS2 (1 / 2) 0 id 1 2 = id 2 := by
  have hG2 : Real.Gamma (2 : ℝ) = 1 := by simp
  have hG3 : Real.Gamma (3 : ℝ) = 2 := by
    simpa [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num] using Real.Gamma_nat_eq_factorial 2
  have hp2 : paperDelta 2 1 0 1 2 = 5 := by
    rw [paperDelta_two, paperDelta_one, show 2 * (1 : ℝ) + 1 = 3 by norm_num,
      show (1 : ℝ) + 1 = 2 by norm_num, hG3, hG2]; norm_num
  have hr2 : repairedDelta 2 1 0 1 2 = 1 := by rw [repairedDelta_alpha_one]; norm_num
  have hp1 : paperDelta 1 1 0 1 2 = 1 := by rw [paperDelta_one]; norm_num
  have hr1 : repairedDelta 1 1 0 1 2 = 1 := by rw [repairedDelta_alpha_one]; norm_num
  have hd1 : deriv (fun t : ℝ ↦ t ^ 2) 1 = 2 := by simp [(hasDerivAt_pow 2 (1 : ℝ)).deriv]
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2) 1 = 2 := by
    have hderiv_all : deriv (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ 2 * t := by
      ext t; simp [(hasDerivAt_pow 2 t).deriv]
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_all]
    simp [((hasDerivAt_id' (1 : ℝ)).const_mul (2 : ℝ)).deriv]
  have hid_eq : (fun t : ℝ ↦ (t - 0) ^ (2 * (1 / 2 : ℝ))) = (id : ℝ → ℝ) := by
    ext t; simp [Real.rpow_one]
  have hid_half_pap : paperFrTS2 (1 / 2) 0 id 1 2 ≠ id 2 := by
    have hlt := erratum2_paperFrTS2_gt_rpow (α := 1 / 2) (a := 0) (x₀ := 1) (x := 2)
      (by norm_num) (by norm_num) zero_lt_one one_lt_two
    have h2 : (2 - 0 : ℝ) ^ (2 * (1 / 2 : ℝ)) = 2 := by norm_num
    rw [h2, hid_eq] at hlt; exact hlt.ne'
  have hid_half_rep : repairedFrTS2 (1 / 2) 0 id 1 2 = id 2 := by
    have heq := repairedFrTS2_exact_rpow (α := 1 / 2) (a := 0) (x₀ := 1)
      (by norm_num) (by norm_num) zero_lt_one 0 0 1 2
    have hfun : (fun t : ℝ ↦ 0 + 0 * (t - 0) ^ (1 / 2 : ℝ) + 1 * (t - 0) ^ (2 * (1 / 2 : ℝ))) =
        (id : ℝ → ℝ) := by ext t; simp [Real.rpow_one]
    rw [hfun] at heq; simpa using heq
  refine ⟨hp2, hr2, ⟨?_, by norm_num⟩, ?_, hid_half_pap, hid_half_rep⟩
  · rw [hp1, hp2, hd1, hd2, hG2, hG3]; norm_num
  · rw [hr1, hr2, hd1, hd2, hG2, hG3]; norm_num

end FractionalTaylorSeries

end Papers.arxiv_2509_12209
