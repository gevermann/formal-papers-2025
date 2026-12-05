module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahman Baza, Mohamed Rossafi, Arul
   Joseph Gnanaprakasam, "Stability of quadratic functional equation in modular spaces",
   arXiv:2505.07822, https://arxiv.org/abs/2505.07822. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalEquation.Quadratic
public import PaperLib.Analysis.ModularSpace.FNorm

/-!
# Stability of the Three-Variable Quadratic Functional Equation in β-Homogeneous Banach Spaces

This module formalizes Section 4 (Theorem 4.1 and Corollary 4.1) of Abderrahman Baza, Mohamed
Rossafi, and Arul Joseph Gnanaprakasam, "Stability of quadratic functional equation in modular
spaces" (`arXiv:2505.07822`), under standard Lean axioms. For an additive commutative group `X`
and a complete $\beta$-homogeneous $F$-normed space `Y` (`ModularSpace.IsBetaHomogeneousFNorm`),
we prove Găvruța-type and classical Hyers–Ulam stability of the three-variable quadratic
functional equation, together with an intended-domain witness and a non-even counterexample on
`ModularSpace.BetaPowerSpace ℂ (1 / 2)`.

## Main declarations

- `Papers.arxiv_2505_07822.betaSeries`, `betaSeries_def`, `betaSeries_apply`,
  `betaSeries_nonneg`, `betaSeries_eq_div`, `betaSeries_const`: dyadic $\beta$-weighted control
  series and constant evaluation $\varepsilon / (4^\beta - 1)$.
- `Papers.arxiv_2505_07822.isQuadraticMap_eq_of_norm_sub_le_betaSeries`: uniqueness of
  quadratic approximations within `betaSeries`.
- `Papers.arxiv_2505_07822.theorem4_1_general`, `theorem4_1_even`,
  `theorem4_1_complex_general`, `theorem4_1_complex_even`: Găvruța-type stability over `𝕜` and
  `ℂ`, unconditionally at `(x, 0, x)` and for even `φ` at `(x, x, 0)`.
- `Papers.arxiv_2505_07822.corollary4_1_general`, `corollary4_1`: Hyers–Ulam stability with
  bound $\varepsilon / (4^\beta - 1)$, plus `corollary4_1_betaPowerSpace_half_witness` and
  `not_even_bound_theorem4_1_witness` on `ModularSpace.BetaPowerSpace ℂ (1 / 2)`.

## Source correspondence

- `main.tex` (Section 4, lines 418–534):
  - Definition 4.1 (`lines 419–431`): imported from `PaperLib.Analysis.ModularSpace.FNorm`.
  - Equation `\eqref{Eq-4.1}` (`lines 444–446`): `betaSeries`, `betaSeries_def`,
    `betaSeries_apply`, `betaSeries_nonneg`, `betaSeries_eq_div`.
  - Theorem 4.1 (`lines 442–523`, `\eqref{Eq-12}`–`\eqref{Eq-16}`):
    `isQuadraticMap_eq_of_norm_sub_le_betaSeries`, `theorem4_1_general`, `theorem4_1_even`,
    `theorem4_1_complex_general`, `theorem4_1_complex_even`.
  - Corollary 4.1 (`lines 526–534`): `betaSeries_const`, `corollary4_1_general`, `corollary4_1`.

## Formalization Notes

1. **Evaluation triple without evenness in Theorem 4.1 (`main.tex:453–463`)**: Setting
   `x = y, z = 0` in `\eqref{Eq-12}` gives `φ (2 • x) - 3 • φ x - φ (-x)`, equaling
   `φ (2 • x) - 4 • φ x` only when `φ` is even. Evaluating at `(x, 0, x)` unconditionally gives
   `betaSeries β α x 0 x` (`theorem4_1_general`), `theorem4_1_even` gives `betaSeries β α x x 0`
   for even `φ`, and `not_even_bound_theorem4_1_witness` refutes `(x, x, 0)` without evenness.
-/

public section

namespace Papers.arxiv_2505_07822

open Filter FunctionalEquation ModularSpace
open scoped Topology

section BetaSeries

variable {X : Type*} [AddCommGroup X]

/-- Dyadic $\beta$-weighted control series
$\sum_{j=0}^{\infty} 4^{-\beta(j+1)} \alpha(2^j x, 2^j y, 2^j z)$ associated with a control
function $\alpha : X \to X \to X \to \mathbb{R}$. -/
noncomputable def betaSeries (β : ℝ) (α : X → X → X → ℝ) (x y z : X) : ℝ :=
  ∑' j : ℕ, (4 : ℝ) ^ (-β * (j + 1)) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z)

/-- Function-level definitional equality for `Papers.arxiv_2505_07822.betaSeries`. -/
theorem betaSeries_def (β : ℝ) (α : X → X → X → ℝ) :
    betaSeries β α = fun x y z ↦
      ∑' j : ℕ, (4 : ℝ) ^ (-β * (j + 1)) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z) := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2505_07822.betaSeries`. -/
@[simp, grind =]
theorem betaSeries_apply (β : ℝ) (α : X → X → X → ℝ) (x y z : X) :
    betaSeries β α x y z =
      ∑' j : ℕ, (4 : ℝ) ^ (-β * (j + 1)) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z) := by rfl

/-- Nonnegativity of `betaSeries` whenever the control function `α` is pointwise nonnegative. -/
theorem betaSeries_nonneg {β : ℝ} {α : X → X → X → ℝ}
    (hα_nn : ∀ u v w, 0 ≤ α u v w) (x y z : X) : 0 ≤ betaSeries β α x y z := by
  rw [betaSeries_apply]
  exact tsum_nonneg fun j ↦ mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hα_nn _ _ _)

/-- Division representation of `betaSeries`, rewriting `4 ^ (-β * (j + 1)) * α (...)` as
`α (...) / 4 ^ (β * (j + 1))`. -/
theorem betaSeries_eq_div (β : ℝ) (α : X → X → X → ℝ) (x y z : X) :
    betaSeries β α x y z =
      ∑' j : ℕ, α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z) / (4 : ℝ) ^ (β * (j + 1)) := by
  rw [betaSeries_apply]; refine tsum_congr fun j ↦ ?_
  rw [show -β * ((j : ℝ) + 1) = -(β * ((j : ℝ) + 1)) by ring, Real.rpow_neg (by norm_num),
    inv_mul_eq_div]

private lemma rpow_neg_four_mul_succ (β : ℝ) (j : ℕ) :
    (4 : ℝ) ^ (-β * (j + 1)) = (4 : ℝ) ^ (-β) * ((4 : ℝ) ^ (-β)) ^ j := by
  rw [← Real.rpow_natCast ((4 : ℝ) ^ (-β)) j, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_add (by norm_num)]; congr 1; ring

private lemma summable_betaSeries_const {β : ℝ} (hβ : 0 < β) (ε : ℝ) :
    Summable fun j : ℕ ↦ (4 : ℝ) ^ (-β * (j + 1)) * ε := by
  have hr0 : 0 ≤ (4 : ℝ) ^ (-β) := Real.rpow_nonneg (by norm_num) _
  have hr1 : (4 : ℝ) ^ (-β) < 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hβ)
  simpa only [rpow_neg_four_mul_succ] using
    ((summable_geometric_of_lt_one hr0 hr1).mul_left ((4 : ℝ) ^ (-β))).mul_right ε

/-- Closed-form evaluation of `betaSeries` on a constant control function `fun _ _ _ ↦ ε` for
`0 < β`, yielding `ε / (4 ^ β - 1)`. -/
theorem betaSeries_const {β : ℝ} (hβ : 0 < β) (ε : ℝ) (x y z : X) :
    betaSeries β (fun _ _ _ ↦ ε) x y z = ε / ((4 : ℝ) ^ β - 1) := by
  have hr0 : 0 ≤ (4 : ℝ) ^ (-β) := Real.rpow_nonneg (by norm_num) _
  have h4gt : (1 : ℝ) < (4 : ℝ) ^ β := Real.one_lt_rpow (by norm_num) hβ
  have hr1 : (4 : ℝ) ^ (-β) < 1 := by
    rw [Real.rpow_neg (by norm_num)]; exact inv_lt_one_of_one_lt₀ h4gt
  have h4ne : (4 : ℝ) ^ β ≠ 0 := (zero_lt_one.trans h4gt).ne'
  have hsub_ne : (4 : ℝ) ^ β - 1 ≠ 0 := sub_ne_zero.mpr h4gt.ne'
  rw [betaSeries_apply]; simp_rw [rpow_neg_four_mul_succ]
  rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1,
    Real.rpow_neg (by norm_num)]; field_simp

end BetaSeries

section StabilityHelpers

private lemma inv_four_pow_smul_four_pow_smul {𝕜 Y : Type*} [DivisionRing 𝕜] [CharZero 𝕜]
    [AddCommGroup Y] [Module 𝕜 Y] (k : ℕ) (u : Y) : (4⁻¹ : 𝕜) ^ k • (4 ^ k • u) = u := by
  have h4ne : (4 : 𝕜) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [← Nat.cast_smul_eq_nsmul 𝕜, ← mul_smul, Nat.cast_pow, Nat.cast_ofNat, inv_pow,
    inv_mul_cancel₀ h4ne, one_smul]

private lemma smul_two_pow_comm {X : Type*} [AddCommGroup X] {g : X → X}
    (hg : ∀ x, g (2 • x) = 2 • g x) (k : ℕ) (x : X) : g (2 ^ k • x) = 2 ^ k • g x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, ih, hg, ← mul_smul, ← pow_succ]

private lemma betaSeries_two_pow_smul {X : Type*} [AddCommGroup X] (β : ℝ)
    (α : X → X → X → ℝ) (k : ℕ) (u v w : X) :
    (4 : ℝ) ^ (-β * k) * betaSeries β α (2 ^ k • u) (2 ^ k • v) (2 ^ k • w) =
      ∑' j : ℕ, (4 : ℝ) ^ (-β * (j + k + 1)) *
        α (2 ^ (j + k) • u) (2 ^ (j + k) • v) (2 ^ (j + k) • w) := by
  rw [betaSeries_apply, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  have hpow : (4 : ℝ) ^ (-β * (k : ℝ)) * (4 : ℝ) ^ (-β * ((j : ℝ) + 1)) =
      (4 : ℝ) ^ (-β * ((j : ℝ) + (k : ℝ) + 1)) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  rw [← mul_assoc, hpow, ← mul_smul, ← mul_smul, ← mul_smul, ← pow_add]

private lemma tendsto_betaSeries_tail {X : Type*} [AddCommGroup X] {β : ℝ}
    {α : X → X → X → ℝ} {u v w : X}
    (hsum : Summable fun m : ℕ ↦ (4 : ℝ) ^ (-β * (m + 1)) *
      α (2 ^ m • u) (2 ^ m • v) (2 ^ m • w)) :
    Tendsto
      (fun k : ℕ ↦ (4 : ℝ) ^ (-β * k) * betaSeries β α (2 ^ k • u) (2 ^ k • v) (2 ^ k • w))
      atTop (𝓝 0) := by
  let f : ℕ → ℝ := fun m ↦ (4 : ℝ) ^ (-β * (m + 1)) * α (2 ^ m • u) (2 ^ m • v) (2 ^ m • w)
  have heq : ∀ k : ℕ,
      (4 : ℝ) ^ (-β * k) * betaSeries β α (2 ^ k • u) (2 ^ k • v) (2 ^ k • w) =
        (∑' i : ℕ, f i) - ∑ i ∈ Finset.range k, f i := fun k ↦ by
    rw [betaSeries_two_pow_smul]
    have hsplit := hsum.sum_add_tsum_nat_add k
    dsimp only [f] at hsplit ⊢
    have hshift :
        (∑' j : ℕ, (4 : ℝ) ^ (-β * (j + k + 1)) *
            α (2 ^ (j + k) • u) (2 ^ (j + k) • v) (2 ^ (j + k) • w)) =
          ∑' j : ℕ, (4 : ℝ) ^ (-β * (↑(j + k) + 1)) *
            α (2 ^ (j + k) • u) (2 ^ (j + k) • v) (2 ^ (j + k) • w) :=
      tsum_congr fun j ↦ by rw [Nat.cast_add]
    linarith [hsplit, hshift]
  simp_rw [heq]
  have hf_sum : Summable f := hsum
  simpa only [sub_self] using (tendsto_const_nhds (x := ∑' i : ℕ, f i)).sub
    hf_sum.hasSum.tendsto_sum_nat

private lemma norm_dyadic_step_le {X 𝕜 Y : Type*} [AddCommGroup X] [RCLike 𝕜]
    [NormedAddCommGroup Y] [Module 𝕜 Y] {β : ℝ} (hβ : IsBetaHomogeneousFNorm 𝕜 Y β)
    {φ : X → Y} {c : X → ℝ} (hstep : ∀ x, ‖φ (2 • x) - 4 • φ x‖ ≤ c x) (x : X) :
    ‖(4⁻¹ : 𝕜) • φ (2 • x) - φ x‖ ≤ (4 : ℝ) ^ (-β) * c x := by
  have hdiff : (4⁻¹ : 𝕜) • φ (2 • x) - φ x = (4⁻¹ : 𝕜) • (φ (2 • x) - 4 • φ x) := by
    rw [smul_sub, show (4⁻¹ : 𝕜) • (4 • φ x) = φ x by
      simpa only [pow_one] using inv_four_pow_smul_four_pow_smul (𝕜 := 𝕜) 1 (φ x)]
  rw [hdiff, hβ.smul_inv_four]
  exact mul_le_mul_of_nonneg_left (hstep x) (Real.rpow_nonneg (by norm_num) _)

private lemma norm_dyadic_pow_sub_le {X 𝕜 Y : Type*} [AddCommGroup X] [RCLike 𝕜]
    [NormedAddCommGroup Y] [Module 𝕜 Y] {β : ℝ} (hβ : IsBetaHomogeneousFNorm 𝕜 Y β)
    {α : X → X → X → ℝ} {y₀ z₀ : X → X}
    (hy₀ : ∀ x, y₀ (2 • x) = 2 • y₀ x) (hz₀ : ∀ x, z₀ (2 • x) = 2 • z₀ x)
    {φ : X → Y} (hstep : ∀ x, ‖φ (2 • x) - 4 • φ x‖ ≤ α x (y₀ x) (z₀ x)) (k : ℕ) (x : X) :
    ‖(4⁻¹ : 𝕜) ^ k • φ (2 ^ k • x) - φ x‖ ≤
      ∑ j ∈ Finset.range k,
        (4 : ℝ) ^ (-β * (j + 1)) * α (2 ^ j • x) (2 ^ j • y₀ x) (2 ^ j • z₀ x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hsplit : (4⁻¹ : 𝕜) ^ (k + 1) • φ (2 ^ (k + 1) • x) - φ x =
        (4⁻¹ : 𝕜) • ((4⁻¹ : 𝕜) ^ k • φ (2 ^ k • (2 • x)) - φ (2 • x)) +
          ((4⁻¹ : 𝕜) • φ (2 • x) - φ x) := by
      rw [pow_succ', mul_smul, pow_succ, mul_smul, smul_sub]; abel
    have ih2 := mul_le_mul_of_nonneg_left (ih (2 • x))
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (-β))
    have htri : ‖(4⁻¹ : 𝕜) ^ (k + 1) • φ (2 ^ (k + 1) • x) - φ x‖ ≤
        (4 : ℝ) ^ (-β) *
          (∑ j ∈ Finset.range k, (4 : ℝ) ^ (-β * (j + 1)) *
            α (2 ^ j • (2 • x)) (2 ^ j • y₀ (2 • x)) (2 ^ j • z₀ (2 • x))) +
          (4 : ℝ) ^ (-β) * α x (y₀ x) (z₀ x) := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (by
        rw [hβ.smul_inv_four]; exact add_le_add ih2 (norm_dyadic_step_le hβ hstep x))
    refine htri.trans_eq ?_
    rw [Finset.mul_sum, Finset.sum_range_succ']; congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpow : (4 : ℝ) ^ (-β) * (4 : ℝ) ^ (-β * ((j : ℝ) + 1)) =
          (4 : ℝ) ^ (-β * (↑(j + 1) + 1)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
      rw [← mul_assoc, hpow, hy₀ x, hz₀ x, ← mul_smul, ← mul_smul, ← mul_smul, ← pow_succ]
    · simp

private lemma dyadic_cauchySeq {X 𝕜 Y : Type*} [AddCommGroup X] [RCLike 𝕜]
    [NormedAddCommGroup Y] [Module 𝕜 Y] {β : ℝ} (hβ : IsBetaHomogeneousFNorm 𝕜 Y β)
    {α : X → X → X → ℝ} (hα_nn : ∀ x y z, 0 ≤ α x y z)
    {y₀ z₀ : X → X} (hy₀ : ∀ x, y₀ (2 • x) = 2 • y₀ x) (hz₀ : ∀ x, z₀ (2 • x) = 2 • z₀ x)
    {φ : X → Y} (hstep : ∀ x, ‖φ (2 • x) - 4 • φ x‖ ≤ α x (y₀ x) (z₀ x)) (x : X)
    (hsum : Summable fun j : ℕ ↦ (4 : ℝ) ^ (-β * (j + 1)) *
      α (2 ^ j • x) (2 ^ j • y₀ x) (2 ^ j • z₀ x)) :
    CauchySeq (fun n : ℕ ↦ (4⁻¹ : 𝕜) ^ n • φ (2 ^ n • x)) := by
  let u : ℕ → Y := fun n ↦ (4⁻¹ : 𝕜) ^ n • φ (2 ^ n • x)
  let f : ℕ → ℝ := fun j ↦
    (4 : ℝ) ^ (-β * (j + 1)) * α (2 ^ j • x) (2 ^ j • y₀ x) (2 ^ j • z₀ x)
  let S : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, f j
  have hS_cauchy : CauchySeq S := hsum.hasSum.tendsto_sum_nat.cauchySeq
  have hdist_le_of_le : ∀ {m n : ℕ}, m ≤ n → dist (u n) (u m) ≤ dist (S n) (S m) := by
    intro m n hmn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hdiff : u (m + d) - u m =
        (4⁻¹ : 𝕜) ^ m • ((4⁻¹ : 𝕜) ^ d • φ (2 ^ d • (2 ^ m • x)) - φ (2 ^ m • x)) := by
      dsimp only [u]; rw [smul_sub, ← mul_smul, ← pow_add, ← mul_smul, ← pow_add, add_comm d m]
    have hscaled : dist (u (m + d)) (u m) ≤ ∑ j ∈ Finset.range d, f (m + j) := by
      rw [dist_eq_norm, hdiff, hβ.smul_inv_four_pow]
      refine (mul_le_mul_of_nonneg_left (norm_dyadic_pow_sub_le hβ hy₀ hz₀ hstep d (2 ^ m • x))
        (Real.rpow_nonneg (by norm_num) _)).trans_eq ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpow : (4 : ℝ) ^ (-β * (m : ℝ)) * (4 : ℝ) ^ (-β * ((j : ℝ) + 1)) =
          (4 : ℝ) ^ (-β * (↑(m + j) + 1)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
      rw [← mul_assoc, hpow, smul_two_pow_comm hy₀, smul_two_pow_comm hz₀,
        ← mul_smul, ← mul_smul, ← mul_smul, ← pow_add, add_comm j m]
    have hsum_diff : ∑ j ∈ Finset.range d, f (m + j) = S (m + d) - S m := by
      dsimp only [S]; rw [Finset.sum_range_add, add_sub_cancel_left]
    have hnn : 0 ≤ S (m + d) - S m := hsum_diff ▸ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hα_nn _ _ _)
    rw [Real.dist_eq, abs_of_nonneg hnn]; exact hscaled.trans_eq hsum_diff
  rw [Metric.cauchySeq_iff] at hS_cauchy ⊢
  intro ε hε; obtain ⟨N, hN⟩ := hS_cauchy ε hε
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · rw [dist_comm]; exact (hdist_le_of_le hmn).trans_lt (hN n hn m hm)
  · exact (hdist_le_of_le hnm).trans_lt (hN m hm n hn)

private lemma exists_dyadic_limit_quadratic {X 𝕜 Y : Type*} [AddCommGroup X] [RCLike 𝕜]
    [NormedAddCommGroup Y] [Module 𝕜 Y] [CompleteSpace Y] {β : ℝ}
    (hβ : IsBetaHomogeneousFNorm 𝕜 Y β) {α : X → X → X → ℝ} (hα_nn : ∀ x y z, 0 ≤ α x y z)
    (hα_sum : ∀ x y z,
      Summable fun j : ℕ ↦ (4 : ℝ) ^ (-β * (j + 1)) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z))
    {φ : X → Y} (hφ_ineq : ∀ x y z, ‖threeVarQuadraticResidual φ x y z‖ ≤ α x y z)
    {y₀ z₀ : X → X} (hy₀ : ∀ x, y₀ (2 • x) = 2 • y₀ x) (hz₀ : ∀ x, z₀ (2 • x) = 2 • z₀ x)
    (hstep : ∀ x, ‖φ (2 • x) - 4 • φ x‖ ≤ α x (y₀ x) (z₀ x)) :
    ∃ h : X → Y, IsQuadraticMap h ∧
      (∀ x, ‖φ x - h x‖ ≤ betaSeries β α x (y₀ x) (z₀ x)) ∧
      ∀ x, Tendsto (fun n : ℕ ↦ (4⁻¹ : 𝕜) ^ n • φ (2 ^ n • x)) atTop (𝓝 (h x)) := by
  let u : X → ℕ → Y := fun x n ↦ (4⁻¹ : 𝕜) ^ n • φ (2 ^ n • x)
  choose h hlim using fun x ↦ cauchySeq_tendsto_of_complete
    (dyadic_cauchySeq hβ hα_nn hy₀ hz₀ hstep x (hα_sum x (y₀ x) (z₀ x)))
  have hbound : ∀ x, ‖φ x - h x‖ ≤ betaSeries β α x (y₀ x) (z₀ x) := fun x ↦ by
    have hsum_lim : Tendsto
        (fun n ↦ ∑ j ∈ Finset.range n,
          (4 : ℝ) ^ (-β * (j + 1)) * α (2 ^ j • x) (2 ^ j • y₀ x) (2 ^ j • z₀ x))
        atTop (𝓝 (betaSeries β α x (y₀ x) (z₀ x))) := by
      rw [betaSeries_apply]; exact (hα_sum x (y₀ x) (z₀ x)).hasSum.tendsto_sum_nat
    refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (hlim x)).norm hsum_lim
      (Filter.Eventually.of_forall fun n ↦ ?_)
    simpa only [norm_sub_rev] using norm_dyadic_pow_sub_le hβ hy₀ hz₀ hstep n x
  have hthree : IsThreeVarQuadratic h := by
    rw [isThreeVarQuadratic_iff_residual_eq_zero]; intro x y z
    have hres_lim : Tendsto (fun n ↦ threeVarQuadraticResidual (fun t ↦ u t n) x y z)
        atTop (𝓝 (threeVarQuadraticResidual h x y z)) := by
      simp only [threeVarQuadraticResidual_apply]
      exact (((((((((hlim _).add (hlim _)).add (hlim _)).sub (hlim _)).sub
        (hlim _)).sub (hlim _)).sub (hlim _)).sub (hlim _)).sub (hlim _))
    have hres_norm_le : ∀ n : ℕ, ‖threeVarQuadraticResidual (fun t ↦ u t n) x y z‖ ≤
        (4 : ℝ) ^ β * ((4 : ℝ) ^ (-β * (n + 1)) * α (2 ^ n • x) (2 ^ n • y) (2 ^ n • z)) := by
      intro n
      have hrew : threeVarQuadraticResidual (fun t ↦ u t n) x y z =
          (4⁻¹ : 𝕜) ^ n • threeVarQuadraticResidual φ (2 ^ n • x) (2 ^ n • y) (2 ^ n • z) := by
        change threeVarQuadraticResidual ((4⁻¹ : 𝕜) ^ n • (fun t ↦ φ (2 ^ n • t))) x y z = _
        rw [threeVarQuadraticResidual_smul]
        simp only [threeVarQuadraticResidual_apply, smul_add, smul_sub]
      have hpow : (4 : ℝ) ^ (-β * (n : ℝ)) =
          (4 : ℝ) ^ β * (4 : ℝ) ^ (-β * ((n : ℝ) + 1)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      rw [hrew, hβ.smul_inv_four_pow, hpow, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hφ_ineq _ _ _) (Real.rpow_nonneg (by norm_num) _))
        (Real.rpow_nonneg (by norm_num) _)
    have hzero_bound : Tendsto
        (fun n : ℕ ↦ (4 : ℝ) ^ β *
          ((4 : ℝ) ^ (-β * (n + 1)) * α (2 ^ n • x) (2 ^ n • y) (2 ^ n • z)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (hα_sum x y z).tendsto_atTop_zero
    exact tendsto_nhds_unique hres_lim (tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero_bound
        (fun n ↦ norm_nonneg _) hres_norm_le))
  exact ⟨h, (isThreeVarQuadratic_iff_isQuadraticMap_of_module 𝕜 h).mp hthree, hbound, hlim⟩

end StabilityHelpers

section Theorems

/-- Uniqueness of a quadratic map approximating `φ` within `betaSeries β α (·) (y₀ ·) (z₀ ·)`
in a `β`-homogeneous $F$-normed space over `𝕜` (`[RCLike 𝕜]`), for evaluation components
`y₀, z₀ : X → X` commuting with doubling (`2 • ·`). -/
theorem isQuadraticMap_eq_of_norm_sub_le_betaSeries {X 𝕜 Y : Type*} [AddCommGroup X] [RCLike 𝕜]
    [NormedAddCommGroup Y] [Module 𝕜 Y] {β : ℝ} (hβ : IsBetaHomogeneousFNorm 𝕜 Y β)
    {α : X → X → X → ℝ} {y₀ z₀ : X → X}
    (hy₀ : ∀ x, y₀ (2 • x) = 2 • y₀ x) (hz₀ : ∀ x, z₀ (2 • x) = 2 • z₀ x)
    (hα_sum : ∀ x, Summable fun j : ℕ ↦
      (4 : ℝ) ^ (-β * (j + 1)) * α (2 ^ j • x) (2 ^ j • y₀ x) (2 ^ j • z₀ x))
    {φ h₁ h₂ : X → Y} (hq₁ : IsQuadraticMap h₁) (hq₂ : IsQuadraticMap h₂)
    (hb₁ : ∀ x, ‖φ x - h₁ x‖ ≤ betaSeries β α x (y₀ x) (z₀ x))
    (hb₂ : ∀ x, ‖φ x - h₂ x‖ ≤ betaSeries β α x (y₀ x) (z₀ x)) : h₁ = h₂ := by
  funext x
  have hle : ∀ k : ℕ, ‖h₁ x - h₂ x‖ ≤
      2 * ((4 : ℝ) ^ (-β * k) * betaSeries β α (2 ^ k • x) (2 ^ k • y₀ x) (2 ^ k • z₀ x)) := by
    intro k
    have hdiff : h₁ x - h₂ x = (4⁻¹ : 𝕜) ^ k • (h₁ (2 ^ k • x) - φ (2 ^ k • x)) +
        (4⁻¹ : 𝕜) ^ k • (φ (2 ^ k • x) - h₂ (2 ^ k • x)) := by
      rw [← smul_add, sub_add_sub_cancel, smul_sub, hq₁.map_two_pow_smul_of_module 𝕜 k x,
        hq₂.map_two_pow_smul_of_module 𝕜 k x, inv_four_pow_smul_four_pow_smul,
        inv_four_pow_smul_four_pow_smul]
    have h1 := hb₁ (2 ^ k • x); have h2 := hb₂ (2 ^ k • x)
    rw [smul_two_pow_comm hy₀, smul_two_pow_comm hz₀] at h1 h2
    have hsum_le : ‖h₁ x - h₂ x‖ ≤
        (4 : ℝ) ^ (-β * k) * betaSeries β α (2 ^ k • x) (2 ^ k • y₀ x) (2 ^ k • z₀ x) +
          (4 : ℝ) ^ (-β * k) * betaSeries β α (2 ^ k • x) (2 ^ k • y₀ x) (2 ^ k • z₀ x) := by
      rw [hdiff]; refine (norm_add_le _ _).trans ?_
      rw [hβ.smul_inv_four_pow, hβ.smul_inv_four_pow, norm_sub_rev (h₁ _)]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by norm_num) _))
        (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by norm_num) _))
    exact hsum_le.trans_eq (by ring)
  have hlim : Tendsto (fun k : ℕ ↦ 2 * ((4 : ℝ) ^ (-β * k) *
      betaSeries β α (2 ^ k • x) (2 ^ k • y₀ x) (2 ^ k • z₀ x))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_betaSeries_tail (hα_sum x))
  have h0 : ‖h₁ x - h₂ x‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Filter.Eventually.of_forall hle)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))

/-- Găvruța-type stability of the three-variable quadratic functional equation in a complete
`β`-homogeneous $F$-normed space over `𝕜` (`[RCLike 𝕜]`): assuming `0 ≤ α x y z`, dyadic
summability of `4 ^ (-β * (j + 1)) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z)`, and
`‖threeVarQuadraticResidual φ x y z‖ ≤ α x y z`, there exists a unique quadratic map `h`
approximating `φ` within `betaSeries β α x 0 x` and given pointwise by the dyadic limit
`(4⁻¹ : 𝕜) ^ n • φ (2 ^ n • x)`. -/
theorem theorem4_1_general {X 𝕜 Y : Type*} [AddCommGroup X] [RCLike 𝕜]
    [NormedAddCommGroup Y] [Module 𝕜 Y] [CompleteSpace Y] {β : ℝ}
    (hβ : IsBetaHomogeneousFNorm 𝕜 Y β) {α : X → X → X → ℝ} (hα_nn : ∀ x y z, 0 ≤ α x y z)
    (hα_sum : ∀ x y z,
      Summable fun j : ℕ ↦ (4 : ℝ) ^ (-β * (j + 1)) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z))
    {φ : X → Y} (hφ_ineq : ∀ x y z, ‖threeVarQuadraticResidual φ x y z‖ ≤ α x y z) :
    ∃ h : X → Y, (IsQuadraticMap h ∧ (∀ x, ‖φ x - h x‖ ≤ betaSeries β α x 0 x) ∧
        ∀ x, Tendsto (fun n : ℕ ↦ (4⁻¹ : 𝕜) ^ n • φ (2 ^ n • x)) atTop (𝓝 (h x))) ∧
      ∀ h' : X → Y, IsQuadraticMap h' →
        (∀ x, ‖φ x - h' x‖ ≤ betaSeries β α x 0 x) → h' = h := by
  have hstep : ∀ x, ‖φ (2 • x) - 4 • φ x‖ ≤ α x 0 x := fun x ↦ by
    rw [← threeVarQuadraticResidual_two_smul_self]; exact hφ_ineq x 0 x
  obtain ⟨h, hq, hb, hlim⟩ := exists_dyadic_limit_quadratic hβ hα_nn hα_sum hφ_ineq
    (y₀ := fun _ ↦ 0) (z₀ := id) (fun _ ↦ (smul_zero 2).symm) (fun _ ↦ rfl) hstep
  exact ⟨h, ⟨hq, hb, hlim⟩, fun h' hq' hb' ↦
    isQuadraticMap_eq_of_norm_sub_le_betaSeries hβ (y₀ := fun _ ↦ 0) (z₀ := id)
      (fun _ ↦ (smul_zero 2).symm) (fun _ ↦ rfl) (fun x ↦ hα_sum x 0 x) hq' hq hb' hb⟩

/-- Găvruța-type stability of the three-variable quadratic functional equation in a complete
`β`-homogeneous $F$-normed space over `𝕜` (`[RCLike 𝕜]`) for an even map `φ`
(`∀ x, φ (-x) = φ x`) satisfying `0 ≤ α x y z`, dyadic summability of `α`, and
`‖threeVarQuadraticResidual φ x y z‖ ≤ α x y z`, yielding the `(x, x, 0)` error bound
`betaSeries β α x x 0` and dyadic limit formula. -/
theorem theorem4_1_even {X 𝕜 Y : Type*} [AddCommGroup X] [RCLike 𝕜]
    [NormedAddCommGroup Y] [Module 𝕜 Y] [CompleteSpace Y] {β : ℝ}
    (hβ : IsBetaHomogeneousFNorm 𝕜 Y β) {α : X → X → X → ℝ} (hα_nn : ∀ x y z, 0 ≤ α x y z)
    (hα_sum : ∀ x y z,
      Summable fun j : ℕ ↦ (4 : ℝ) ^ (-β * (j + 1)) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z))
    {φ : X → Y} (heven : ∀ x, φ (-x) = φ x)
    (hφ_ineq : ∀ x y z, ‖threeVarQuadraticResidual φ x y z‖ ≤ α x y z) :
    ∃ h : X → Y, (IsQuadraticMap h ∧ (∀ x, ‖φ x - h x‖ ≤ betaSeries β α x x 0) ∧
        ∀ x, Tendsto (fun n : ℕ ↦ (4⁻¹ : 𝕜) ^ n • φ (2 ^ n • x)) atTop (𝓝 (h x))) ∧
      ∀ h' : X → Y, IsQuadraticMap h' →
        (∀ x, ‖φ x - h' x‖ ≤ betaSeries β α x x 0) → h' = h := by
  have hstep : ∀ x, ‖φ (2 • x) - 4 • φ x‖ ≤ α x x 0 := fun x ↦ by
    have h4 : 4 • φ x = 3 • φ x + φ x := by
      rw [show (4 : ℕ) = 3 + 1 from rfl, add_nsmul, one_nsmul]
    rw [show φ (2 • x) - 4 • φ x = threeVarQuadraticResidual φ x x 0 by
      rw [threeVarQuadraticResidual_self_self_zero, heven x, sub_sub, h4]]
    exact hφ_ineq x x 0
  obtain ⟨h, hq, hb, hlim⟩ := exists_dyadic_limit_quadratic hβ hα_nn hα_sum hφ_ineq
    (y₀ := id) (z₀ := fun _ ↦ 0) (fun _ ↦ rfl) (fun _ ↦ (smul_zero 2).symm) hstep
  exact ⟨h, ⟨hq, hb, hlim⟩, fun h' hq' hb' ↦
    isQuadraticMap_eq_of_norm_sub_le_betaSeries hβ (y₀ := id) (z₀ := fun _ ↦ 0)
      (fun _ ↦ rfl) (fun _ ↦ (smul_zero 2).symm) (fun x ↦ hα_sum x x 0) hq' hq hb' hb⟩

/-- Specialization of `Papers.arxiv_2505_07822.theorem4_1_general` to a complete
`β`-homogeneous complex Banach space (`𝕜 = ℂ`). -/
theorem theorem4_1_complex_general {X Y : Type*} [AddCommGroup X]
    [NormedAddCommGroup Y] [Module ℂ Y] [CompleteSpace Y] {β : ℝ}
    (hβ : IsBetaHomogeneousFNorm ℂ Y β) {α : X → X → X → ℝ} (hα_nn : ∀ x y z, 0 ≤ α x y z)
    (hα_sum : ∀ x y z,
      Summable fun j : ℕ ↦ (4 : ℝ) ^ (-β * (j + 1)) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z))
    {φ : X → Y} (hφ_ineq : ∀ x y z, ‖threeVarQuadraticResidual φ x y z‖ ≤ α x y z) :
    ∃ h : X → Y, (IsQuadraticMap h ∧ (∀ x, ‖φ x - h x‖ ≤ betaSeries β α x 0 x) ∧
        ∀ x, Tendsto (fun n : ℕ ↦ (4⁻¹ : ℂ) ^ n • φ (2 ^ n • x)) atTop (𝓝 (h x))) ∧
      ∀ h' : X → Y, IsQuadraticMap h' →
        (∀ x, ‖φ x - h' x‖ ≤ betaSeries β α x 0 x) → h' = h :=
  theorem4_1_general hβ hα_nn hα_sum hφ_ineq

/-- Specialization of `Papers.arxiv_2505_07822.theorem4_1_even` to a complete `β`-homogeneous
complex Banach space (`𝕜 = ℂ`) for an even map `φ`. -/
theorem theorem4_1_complex_even {X Y : Type*} [AddCommGroup X]
    [NormedAddCommGroup Y] [Module ℂ Y] [CompleteSpace Y] {β : ℝ}
    (hβ : IsBetaHomogeneousFNorm ℂ Y β) {α : X → X → X → ℝ} (hα_nn : ∀ x y z, 0 ≤ α x y z)
    (hα_sum : ∀ x y z,
      Summable fun j : ℕ ↦ (4 : ℝ) ^ (-β * (j + 1)) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z))
    {φ : X → Y} (heven : ∀ x, φ (-x) = φ x)
    (hφ_ineq : ∀ x y z, ‖threeVarQuadraticResidual φ x y z‖ ≤ α x y z) :
    ∃ h : X → Y, (IsQuadraticMap h ∧ (∀ x, ‖φ x - h x‖ ≤ betaSeries β α x x 0) ∧
        ∀ x, Tendsto (fun n : ℕ ↦ (4⁻¹ : ℂ) ^ n • φ (2 ^ n • x)) atTop (𝓝 (h x))) ∧
      ∀ h' : X → Y, IsQuadraticMap h' →
        (∀ x, ‖φ x - h' x‖ ≤ betaSeries β α x x 0) → h' = h :=
  theorem4_1_even hβ hα_nn hα_sum heven hφ_ineq

/-- Classical Hyers–Ulam stability of the three-variable quadratic functional equation in a
complete `β`-homogeneous $F$-normed space over `𝕜` (`[RCLike 𝕜]`) with uniform residual bound
`ε ≥ 0`, yielding a unique quadratic map `h` satisfying `‖φ x - h x‖ ≤ ε / (4 ^ β - 1)`. -/
theorem corollary4_1_general {X 𝕜 Y : Type*} [AddCommGroup X] [RCLike 𝕜]
    [NormedAddCommGroup Y] [Module 𝕜 Y] [CompleteSpace Y] {β ε : ℝ}
    (hβ : IsBetaHomogeneousFNorm 𝕜 Y β) (hε : 0 ≤ ε) {φ : X → Y}
    (hφ_ineq : ∀ x y z, ‖threeVarQuadraticResidual φ x y z‖ ≤ ε) :
    ∃! h : X → Y, IsQuadraticMap h ∧ ∀ x, ‖φ x - h x‖ ≤ ε / ((4 : ℝ) ^ β - 1) := by
  let α : X → X → X → ℝ := fun _ _ _ ↦ ε
  have hα_sum : ∀ x y z : X, Summable fun j : ℕ ↦ (4 : ℝ) ^ (-β * (j + 1)) * α (2 ^ j • x)
      (2 ^ j • y) (2 ^ j • z) := fun _ _ _ ↦ summable_betaSeries_const hβ.pos ε
  obtain ⟨h, ⟨hq, hbd, _⟩, _⟩ := theorem4_1_general hβ (fun _ _ _ ↦ hε) hα_sum hφ_ineq
  have hconst : ∀ x : X, betaSeries β α x 0 x = ε / ((4 : ℝ) ^ β - 1) :=
    fun x ↦ betaSeries_const hβ.pos ε x 0 x
  refine ⟨h, ⟨hq, fun x ↦ (hbd x).trans_eq (hconst x)⟩, fun h' ⟨hq', hbd'⟩ ↦ ?_⟩
  exact isQuadraticMap_eq_of_norm_sub_le_betaSeries hβ (y₀ := fun _ ↦ 0) (z₀ := id)
    (fun _ ↦ (smul_zero 2).symm) (fun _ ↦ rfl) (fun x ↦ hα_sum x 0 x) hq' hq
    (fun x ↦ (hbd' x).trans_eq (hconst x).symm) hbd

/-- Classical Hyers–Ulam stability of the three-variable quadratic functional equation in a
complete `β`-homogeneous complex Banach space (`IsBetaHomogeneousFNorm ℂ Y β`) with uniform
residual bound `ε ≥ 0`, yielding a unique quadratic map `h` satisfying
`‖φ x - h x‖ ≤ ε / (4 ^ β - 1)`. -/
theorem corollary4_1 {X Y : Type*} [AddCommGroup X]
    [NormedAddCommGroup Y] [Module ℂ Y] [CompleteSpace Y] {β ε : ℝ}
    (hβ : IsBetaHomogeneousFNorm ℂ Y β) (hε : 0 ≤ ε) {φ : X → Y}
    (hφ_ineq : ∀ x y z, ‖threeVarQuadraticResidual φ x y z‖ ≤ ε) :
    ∃! h : X → Y, IsQuadraticMap h ∧ ∀ x, ‖φ x - h x‖ ≤ ε / ((4 : ℝ) ^ β - 1) :=
  corollary4_1_general hβ hε hφ_ineq

end Theorems

section Witnesses

private lemma norm_threeVarQuadraticResidual_le_sum {X E : Type*} [AddCommGroup X]
    [NormedAddCommGroup E] (f : X → E) (x y z : X) :
    ‖threeVarQuadraticResidual f x y z‖ ≤
      ‖f (x + y - z)‖ + ‖f (x + z - y)‖ + ‖f (y + z - x)‖ + ‖f (x - y)‖ +
        ‖f (x - z)‖ + ‖f (z - y)‖ + ‖f x‖ + ‖f y‖ + ‖f z‖ := by
  rw [threeVarQuadraticResidual_apply]
  linarith [norm_sub_le (f (x + y - z) + f (x + z - y) + f (y + z - x) - f (x - y) -
      f (x - z) - f (z - y) - f x - f y) (f z),
    norm_sub_le (f (x + y - z) + f (x + z - y) + f (y + z - x) - f (x - y) -
      f (x - z) - f (z - y) - f x) (f y),
    norm_sub_le (f (x + y - z) + f (x + z - y) + f (y + z - x) - f (x - y) -
      f (x - z) - f (z - y)) (f x),
    norm_sub_le (f (x + y - z) + f (x + z - y) + f (y + z - x) - f (x - y) - f (x - z))
      (f (z - y)),
    norm_sub_le (f (x + y - z) + f (x + z - y) + f (y + z - x) - f (x - y)) (f (x - z)),
    norm_sub_le (f (x + y - z) + f (x + z - y) + f (y + z - x)) (f (x - y)),
    norm_add_le (f (x + y - z) + f (x + z - y)) (f (y + z - x)),
    norm_add_le (f (x + y - z)) (f (x + z - y))]

private lemma isQuadraticMap_normSq_betaHalf :
    IsQuadraticMap (fun z : ℂ ↦ (BetaPowerSpace.ofVal ((‖z‖ ^ 2 : ℝ) : ℂ) :
      BetaPowerSpace ℂ (1 / 2))) := by
  rw [isQuadraticMap_iff]; intro x y
  have hsq := (isQuadraticMap_iff _).mp isQuadraticMap_normSq_complex x y
  simp only [two_nsmul] at hsq ⊢
  refine BetaPowerSpace.val_injective ?_; simp only [BetaPowerSpace.add_val]; exact_mod_cast hsq

/-- Intended-domain witness on the non-normable `(1 / 2)`-homogeneous complex Banach space
`BetaPowerSpace ℂ (1 / 2)`: the perturbed map
`z ↦ ofVal ((‖z‖ ^ 2 : ℝ) + if z = 0 then 0 else 1)` from `ℂ` into `BetaPowerSpace ℂ (1 / 2)`
vanishes at `0`, is not quadratic, has three-variable quadratic residual bounded by `9`, and
admits `z ↦ ofVal (‖z‖ ^ 2)` as its unique quadratic approximation within
`9 / (4 ^ (1 / 2) - 1)`. -/
theorem corollary4_1_betaPowerSpace_half_witness :
    let φ : ℂ → BetaPowerSpace ℂ (1 / 2) :=
      fun z ↦ BetaPowerSpace.ofVal ((‖z‖ ^ 2 : ℝ) + if z = 0 then (0 : ℂ) else 1)
    let q : ℂ → BetaPowerSpace ℂ (1 / 2) := fun z ↦ BetaPowerSpace.ofVal ((‖z‖ ^ 2 : ℝ) : ℂ)
    (¬ ∃ (_ : NormedSpace ℂ (BetaPowerSpace ℂ (1 / 2))), True) ∧
      φ 0 = 0 ∧ (¬ IsQuadraticMap φ) ∧
      (∀ x y z, ‖threeVarQuadraticResidual φ x y z‖ ≤ (9 : ℝ)) ∧
      ∃! h : ℂ → BetaPowerSpace ℂ (1 / 2), IsQuadraticMap h ∧
        (∀ x, ‖φ x - h x‖ ≤ (9 : ℝ) / ((4 : ℝ) ^ (1 / 2 : ℝ) - 1)) ∧ h = q := by
  intro φ q
  have hφ0 : φ 0 = 0 := BetaPowerSpace.val_injective (by simp [φ])
  have hnotq : ¬ IsQuadraticMap φ := fun hq ↦ by
    have hval := congrArg BetaPowerSpace.val ((isQuadraticMap_iff _).mp hq 1 1)
    have h2ne : (1 : ℂ) + 1 ≠ 0 := by norm_num
    simp only [φ, BetaPowerSpace.add_val, sub_self, two_nsmul, h2ne, ↓reduceIte, one_ne_zero,
      norm_zero, show ‖(1 : ℂ) + 1‖ = 2 by norm_num, norm_one] at hval; norm_num at hval
  let δ : ℂ → BetaPowerSpace ℂ (1 / 2) :=
    fun z ↦ BetaPowerSpace.ofVal (if z = 0 then (0 : ℂ) else 1)
  have hsplit : φ = q + δ := by funext z; rfl
  have hδ_le : ∀ z, ‖δ z‖ ≤ 1 := fun z ↦ by
    rw [BetaPowerSpace.norm_def, BetaPowerSpace.val_ofVal]; split_ifs <;> norm_num
  have hres_le : ∀ x y z, ‖threeVarQuadraticResidual φ x y z‖ ≤ (9 : ℝ) := fun x y z ↦ by
    have hq3 : threeVarQuadraticResidual q x y z = 0 := (isThreeVarQuadratic_iff_residual_eq_zero
      _).mp ((isThreeVarQuadratic_iff_isQuadraticMap_of_module ℂ _).mpr
      isQuadraticMap_normSq_betaHalf) x y z
    rw [hsplit, threeVarQuadraticResidual_add, hq3, zero_add]
    linarith [norm_threeVarQuadraticResidual_le_sum δ x y z, hδ_le (x + y - z),
      hδ_le (x + z - y), hδ_le (y + z - x), hδ_le (x - y), hδ_le (x - z), hδ_le (z - y),
      hδ_le x, hδ_le y, hδ_le z]
  obtain ⟨h, ⟨hq, hbd⟩, huniq⟩ := corollary4_1 isBetaHomogeneousFNorm_betaPowerSpace_complex_half
    (by norm_num) hres_le
  have hq_bd : ∀ z, ‖φ z - q z‖ ≤ (9 : ℝ) / ((4 : ℝ) ^ (1 / 2 : ℝ) - 1) := fun z ↦ by
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) - 1 = 1 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h4, div_one, hsplit, Pi.add_apply, add_sub_cancel_left]
    exact (hδ_le z).trans (by norm_num)
  have heq : h = q := (huniq q ⟨isQuadraticMap_normSq_betaHalf, hq_bd⟩).symm
  refine ⟨not_normedSpace_betaPowerSpace_half, hφ0, hnotq, hres_le, q,
    ⟨isQuadraticMap_normSq_betaHalf, hq_bd, rfl⟩, fun h' ⟨hq', hbd', _⟩ ↦ ?_⟩
  exact (huniq h' ⟨hq', hbd'⟩).trans heq

/-- Counterexample on the non-normable `(1 / 2)`-homogeneous complex Banach space
`BetaPowerSpace ℂ (1 / 2)` demonstrating necessity of evenness for the `(x, x, 0)` error bound:
for the odd embedding `φ = BetaPowerSpace.ofVal : ℂ → BetaPowerSpace ℂ (1 / 2)` and
`α x y z = ‖threeVarQuadraticResidual φ x y z‖`, one has `φ 0 = 0`, `0 ≤ α`, and dyadic
summability of `4 ^ (-(1 / 2) * (j + 1)) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z)`, yet no
quadratic map `h` satisfies `∀ x, ‖φ x - h x‖ ≤ betaSeries (1 / 2) α x x 0`, whereas `h = 0` is
the unique quadratic map satisfying `∀ x, ‖φ x - h x‖ ≤ betaSeries (1 / 2) α x 0 x`. -/
theorem not_even_bound_theorem4_1_witness :
    let φ : ℂ → BetaPowerSpace ℂ (1 / 2) := BetaPowerSpace.ofVal
    let α : ℂ → ℂ → ℂ → ℝ := fun x y z ↦ ‖threeVarQuadraticResidual φ x y z‖
    (¬ ∃ (_ : NormedSpace ℂ (BetaPowerSpace ℂ (1 / 2))), True) ∧
      φ 0 = 0 ∧ (∀ x y z, 0 ≤ α x y z) ∧
      (∀ x y z, Summable fun j : ℕ ↦
        (4 : ℝ) ^ (-(1 / 2 : ℝ) * (j + 1)) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z)) ∧
      (∀ x y z, ‖threeVarQuadraticResidual φ x y z‖ ≤ α x y z) ∧
      (¬ ∃ h : ℂ → BetaPowerSpace ℂ (1 / 2), IsQuadraticMap h ∧
        ∀ x, ‖φ x - h x‖ ≤ betaSeries (1 / 2) α x x 0) ∧
      (∃! h : ℂ → BetaPowerSpace ℂ (1 / 2), IsQuadraticMap h ∧
        (∀ x, ‖φ x - h x‖ ≤ betaSeries (1 / 2) α x 0 x) ∧
        h = 0 ∧ ¬ (‖φ 1 - h 1‖ ≤ betaSeries (1 / 2) α 1 1 0)) := by
  intro φ α
  have hα_eq : ∀ x y z : ℂ, α x y z = (2 * ‖y - x‖) ^ (1 / 2 : ℝ) := fun x y z ↦ by
    have hres_val : (threeVarQuadraticResidual φ x y z).val = 2 * (y - x) := by
      simp only [φ, threeVarQuadraticResidual_apply, BetaPowerSpace.add_val,
        BetaPowerSpace.sub_val]; ring
    dsimp only [α]
    rw [BetaPowerSpace.norm_def, hres_val, norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  have hterm : ∀ (x y z : ℂ) (j : ℕ),
      (4 : ℝ) ^ (-(1 / 2 : ℝ) * (j + 1)) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z) =
        ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j * ((2 : ℝ)⁻¹ * (2 * ‖y - x‖) ^ (1 / 2 : ℝ)) := by
    intro x y z j
    have hnsmul : ‖2 ^ j • y - 2 ^ j • x‖ = (2 : ℝ) ^ j * ‖y - x‖ := by
      rw [← smul_sub, nsmul_eq_mul, norm_mul, Nat.cast_pow, Nat.cast_ofNat, norm_pow,
        show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    have hpow : (4 : ℝ) ^ (-(1 / 2 : ℝ) * ((j : ℝ) + 1)) * ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ) =
        ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j * (2 : ℝ)⁻¹ := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_natCast (2 : ℝ) j,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))) j, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num), ← Real.rpow_neg_one, ← Real.rpow_add (by norm_num)]
      congr 1; ring
    rw [hα_eq, hnsmul, show 2 * ((2 : ℝ) ^ j * ‖y - x‖) = (2 : ℝ) ^ j * (2 * ‖y - x‖) by ring,
      Real.mul_rpow (pow_nonneg (by norm_num) j) (by positivity), ← mul_assoc, hpow, mul_assoc]
  have hα_sum : ∀ x y z : ℂ, Summable fun j : ℕ ↦
      (4 : ℝ) ^ (-(1 / 2 : ℝ) * (j + 1)) * α (2 ^ j • x) (2 ^ j • y) (2 ^ j • z) := fun x y z ↦ by
    simp_rw [hterm]
    refine (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) ?_).mul_right _
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  have hseries_xx0 : ∀ x : ℂ, betaSeries (1 / 2) α x x 0 = 0 := fun x ↦ by
    rw [betaSeries_apply]; simp [hα_eq]
  have hno_even : ¬ ∃ h : ℂ → BetaPowerSpace ℂ (1 / 2), IsQuadraticMap h ∧
      ∀ x, ‖φ x - h x‖ ≤ betaSeries (1 / 2) α x x 0 := by
    rintro ⟨h, hq, hbd⟩
    have hφ_eq : ∀ x : ℂ, h x = φ x := fun x ↦ (sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm ((hbd x).trans_eq (hseries_xx0 x)) (norm_nonneg _)))).symm
    have heven := hq.map_neg (1 : ℂ); rw [hφ_eq, hφ_eq] at heven
    have h1 := congrArg BetaPowerSpace.val heven; simp only [φ] at h1; norm_num at h1
  obtain ⟨h, ⟨hq, hbd, hlim⟩, huniq⟩ :=
    theorem4_1_complex_general isBetaHomogeneousFNorm_betaPowerSpace_complex_half
      (fun _ _ _ ↦ norm_nonneg _) hα_sum (fun _ _ _ ↦ le_rfl)
  have hh0 : h = 0 := by
    funext x
    have hu_eq : (fun n : ℕ ↦ (4⁻¹ : ℂ) ^ n • φ (2 ^ n • x)) =
        fun n : ℕ ↦ BetaPowerSpace.ofVal ((2⁻¹ : ℂ) ^ n * x) := by
      funext n; refine BetaPowerSpace.val_injective ?_
      simp only [φ, BetaPowerSpace.smul_val, nsmul_eq_mul, smul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]; congr 1; rw [← mul_pow]; norm_num
    have hlim_c : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℂ) ^ n * x) atTop (𝓝 (0 : ℂ)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hpow0 : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n * ‖x‖) atTop (𝓝 0) := by
        simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ))
          (by norm_num) (by norm_num)).mul_const ‖x‖
      refine hpow0.congr fun n ↦ ?_
      symm; rw [norm_mul, norm_pow, show ‖(2⁻¹ : ℂ)‖ = (2⁻¹ : ℝ) by norm_num]
    have hlim0 : Tendsto (fun n : ℕ ↦ (4⁻¹ : ℂ) ^ n • φ (2 ^ n • x)) atTop
        (𝓝 (0 : BetaPowerSpace ℂ (1 / 2))) := by
      rw [hu_eq, ← BetaPowerSpace.ofVal_zero]
      exact BetaPowerSpace.uniformContinuous_ofVal.continuous.tendsto 0 |>.comp hlim_c
    exact tendsto_nhds_unique (hlim x) hlim0
  subst hh0
  have hfail : ¬ (‖φ 1 - (0 : ℂ → BetaPowerSpace ℂ (1 / 2)) 1‖ ≤
      betaSeries (1 / 2) α 1 1 0) := by
    rw [hseries_xx0 1, Pi.zero_apply, sub_zero, BetaPowerSpace.norm_def,
      BetaPowerSpace.val_ofVal, norm_one, Real.one_rpow]; norm_num
  exact ⟨not_normedSpace_betaPowerSpace_half, BetaPowerSpace.ofVal_zero,
    fun _ _ _ ↦ norm_nonneg _, hα_sum, fun _ _ _ ↦ le_rfl, hno_even,
    0, ⟨hq, hbd, rfl, hfail⟩, fun h' ⟨hq', hbd', _⟩ ↦ huniq h' hq' hbd'⟩

end Witnesses

end Papers.arxiv_2505_07822
