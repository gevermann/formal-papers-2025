module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yushen Huang, Yifan Sun, "Proximal Flow
   Inspired Multi-Step Methods", arXiv:2501.08146v1, https://arxiv.org/abs/2501.08146v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2501_08146.AlternatingProjections.Spectral
public import Papers.arxiv_2501_08146.AlternatingProjections.Multistep

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Papers.arxiv_2501_08146.Defs

/-!
# Two-Step Heavy-Ball Alternating Projections Acceleration (Theorem 7.2) and Witnesses

Formalizes the two-step Chebyshev / heavy-ball optimal alternating projections acceleration
(Theorem 7.2), intended-domain 2D/4D subspace witnesses, and counterexamples to the preprint's
Theorem 7.2 and vanilla rate formulas from Section 7 of Yushen Huang and Yifan Sun, *Proximal Flow
Inspired Multi-Step Methods* (`arXiv:2501.08146v1`), on `EuclideanSpace ℝ (Fin n)` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `heavyBallXi1`, `heavyBallXi2`, `heavyBallWeights`, `heavyBallWeights_sum`,
  `heavyBallWeights_quarter_eq_bdf2`: repaired optimal `τ = 2` Chebyshev / heavy-ball weights
  and BDF2 specialization at `ρ = 1 / 4`.
* `heavyBall_quad_root_norm_le`: sharp quadratic characteristic root norm bound `‖η‖ ≤ 1 - √ρ`.
* `theorem7_2_heavyBall_asymptotic`, `theorem7_2_heavyBall_nonasymptotic`: asymptotic spectral
  rate and non-asymptotic Jordan-block bound `6 k (1 - √ρ)^{k-2} ‖x₀‖` (and `C (1 + k)
  (1 - √ρ)^k ‖x₀‖` for `ρ < 1`).
* `unitVec2D`, `lineSpan2D`, `witness_2D_subspace_benchmarks`: concrete 2D subspace witnesses
  at angles `π / 3` (`ρ = 3 / 4`) and `π / 6` (`ρ = 1 / 4`).
* `counterexample_conditionGap_nonzero_eig_line24`, `counterexample_vanilla_prefactor_line28`,
  `counterexample_theorem7_2_eq177_weights`, `counterexample_theorem7_2_eq181_missing_prefactor`:
  4D two-eigenvalue witness and counterexamples refuting preprint errata.

## Source correspondence

Anchored to `altproj_proof.tex` (`arXiv:2501.08146v1`, compiled
lines 22--32 and 173--226).

## Formalization Notes

* Line 24: `min_{λ ≠ 0} (1 - λ)` collapses to `0` when `C₁ ⊓ C₂ ≠ ⊥`
  (`counterexample_conditionGap_nonzero_eig_line24`).
* Line 28: `‖r^{(k)}‖ ≤ ρ (1 - ρ)^k ‖x₀‖` fails at `k = 0`
  (`counterexample_vanilla_prefactor_line28`).
* Line 177: misstated weights `((-ρ + √ρ)/(1 - ρ), (1 - √ρ)/(1 - ρ))` fail to achieve
  `(1 - √ρ)` (`counterexample_theorem7_2_eq177_weights`).
* Lines 181 & 222: `O((1 - √ρ)^k)` omits the Jordan-block factor `(1 + c k)`
  (`counterexample_theorem7_2_eq181_missing_prefactor`), and BDF2 corresponds to `ρ = 1 / 4`
  (`λ = 1 - ρ = 3 / 4`), not `ρ = 3 / 4` (`heavyBallWeights_quarter_eq_bdf2`).
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_08146

/-! ### Two-Step Chebyshev / Heavy-Ball Acceleration (Theorem 7.2) -/

section HeavyBallAltProj

/-- First Chebyshev / heavy-ball weight `ξ₁(ρ) = -(1 - √ρ) / (1 + √ρ)`. -/
noncomputable def heavyBallXi1 (ρ : ℝ) : ℝ := -(1 - Real.sqrt ρ) / (1 + Real.sqrt ρ)

/-- Second Chebyshev / heavy-ball weight `ξ₂(ρ) = 2 / (1 + √ρ)`. -/
noncomputable def heavyBallXi2 (ρ : ℝ) : ℝ := 2 / (1 + Real.sqrt ρ)

/-- Repaired optimal `τ = 2` Chebyshev weights `![ξ₁(ρ), ξ₂(ρ)]`. -/
noncomputable def heavyBallWeights (ρ : ℝ) : Fin 2 → ℝ := ![heavyBallXi1 ρ, heavyBallXi2 ρ]

/-- The heavy-ball weights `heavyBallWeights ρ` sum to `1` for any `ρ : ℝ`. -/
theorem heavyBallWeights_sum (ρ : ℝ) : ∑ s : Fin 2, heavyBallWeights ρ s = 1 := by
  have hs : 0 ≤ Real.sqrt ρ := Real.sqrt_nonneg ρ
  simp only [Fin.sum_univ_two, heavyBallWeights, heavyBallXi1, heavyBallXi2,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [show 1 + Real.sqrt ρ ≠ 0 by linarith]; ring

/-- At `ρ = 1/4` (`λ = 1 - ρ = 3/4`), the repaired weights recover BDF2 `(-1/3, 4/3)`. -/
theorem heavyBallWeights_quarter_eq_bdf2 : heavyBallWeights (1 / 4) = ![-1 / 3, 4 / 3] := by
  have hs : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [one_div, Real.sqrt_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  ext i; fin_cases i <;> simp only [heavyBallWeights, heavyBallXi1, heavyBallXi2, hs] <;> norm_num

/-- Sharp quadratic root bound: for `0 ≤ ρ ≤ 1` and `0 ≤ μ ≤ 1 - ρ`, every complex root `η`
of `(ξ₁(ρ) + ξ₂(ρ) η) μ = η²` satisfies `‖η‖ ≤ 1 - √ρ`. -/
theorem heavyBall_quad_root_norm_le {ρ μ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 - ρ) {η : ℂ}
    (hη : (∑ s : Fin 2, (heavyBallWeights ρ s : ℂ) * η ^ s.1) * (μ : ℂ) = η ^ 2) :
    ‖η‖ ≤ 1 - Real.sqrt ρ := by
  set s := Real.sqrt ρ; have hs0 : 0 ≤ s := Real.sqrt_nonneg ρ
  have hs2 : s ^ 2 = ρ := Real.sq_sqrt hρ0; have hs1 : s ≤ 1 := by nlinarith
  have hbc : (1 + (s : ℂ)) ≠ 0 := by exact_mod_cast (by linarith : (1 + s : ℝ) ≠ 0)
  have hq : (1 + (s : ℂ)) * η ^ 2 - 2 * (μ : ℂ) * η + (1 - (s : ℂ)) * (μ : ℂ) = 0 := by
    have hm := congrArg (· * (1 + (s : ℂ))) hη
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, heavyBallWeights, heavyBallXi1,
      heavyBallXi2, Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, mul_one, pow_one,
      Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_add] at hm
    rw [show Real.sqrt ρ = s from rfl] at hm; field_simp [hbc] at hm; linear_combination -hm
  have him : 2 * η.im * ((1 + s) * η.re - μ) = 0 := by
    have := congrArg Complex.im hq; simp [sq] at this; linarith
  have hre : (1 + s) * (η.re ^ 2 - η.im ^ 2) - 2 * μ * η.re + (1 - s) * μ = 0 := by
    have := congrArg Complex.re hq; simp [sq] at this; linarith
  have hreal_eq : (1 + s) * η.re = μ := by
    rcases mul_eq_zero.1 him with h | h
    · have him0 : η.im = 0 := by linarith
      have hsq : ((1 + s) * η.re - μ) ^ 2 ≤ 0 := by
        calc ((1 + s) * η.re - μ) ^ 2 =
              (1 + s) * ((1 + s) * (η.re ^ 2 - η.im ^ 2) - 2 * μ * η.re +
                (1 - s) * μ) + μ * (μ - (1 - s ^ 2)) := by rw [him0]; ring
          _ = μ * (μ - (1 - ρ)) := by rw [hre, hs2]; ring
          _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ0 (by linarith)
      linarith [sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))]
    · linarith
  have hns : ((1 + s) * ‖η‖) ^ 2 ≤ ((1 - s) * (1 + s)) ^ 2 := by
    have hns_eq : ‖η‖ ^ 2 = η.re ^ 2 + η.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    calc ((1 + s) * ‖η‖) ^ 2 = (1 + s) ^ 2 * (η.re ^ 2 + η.im ^ 2) := by rw [mul_pow, hns_eq]
      _ = 2 * ((1 + s) * η.re) ^ 2 -
            (1 + s) * ((1 + s) * (η.re ^ 2 - η.im ^ 2) - 2 * μ * η.re + (1 - s) * μ) -
            2 * μ * ((1 + s) * η.re) + (1 - s ^ 2) * μ := by ring
      _ = (1 - ρ) * μ := by rw [hreal_eq, hre, hs2]; ring
      _ ≤ ((1 - s) * (1 + s)) ^ 2 := by nlinarith [hs2, show 0 ≤ 1 - s by linarith]
  exact (mul_le_mul_iff_left₀ (by linarith : 0 < 1 + s)).1
    (by linarith [(abs_le_of_sq_le_sq' hns (mul_nonneg (sub_nonneg.2 hs1) (by linarith))).2])

/-- Asymptotic spectral heavy-ball rate: for `r > 1 - √ρ`,
`‖r(x^{(k)})‖ ≤ C r^k ‖x₀‖` and `≤ C exp((log r) k) ‖x₀‖`. -/
theorem theorem7_2_heavyBall_asymptotic {n : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) {r : ℝ}
    (hr : 1 - Real.sqrt (altProjConditionGap C₁ C₂) < r) :
    let ρ := altProjConditionGap C₁ C₂
    ∃ C > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ),
      ‖altProjResidual C₁ C₂ (altProjSeq C₁ C₂ (heavyBallWeights ρ) x₀ k)‖ ≤ C * r ^ k * ‖x₀‖ ∧
        ‖altProjResidual C₁ C₂ (altProjSeq C₁ C₂ (heavyBallWeights ρ) x₀ k)‖ ≤
          C * Real.exp ((Real.log r) * k) * ‖x₀‖ := by
  intro ρ; have hρ0 := altProjConditionGap_pos C₁ C₂; have hρ1 := altProjConditionGap_le_one C₁ C₂
  have hr0 : 0 < r := by
    have : Real.sqrt ρ ≤ 1 := by nlinarith [Real.sqrt_nonneg ρ, Real.sq_sqrt hρ0.le]
    linarith
  have hroots : ∀ μ ∈ Set.range (altProjEigenvalues C₁ C₂), μ < 1 → ∀ η : ℂ, η ≠ 0 →
      (∑ s : Fin 2, (heavyBallWeights ρ s : ℂ) * η ^ ((s.1 : ℤ) + 1 - 2)) * (μ : ℂ) = η →
      ‖η‖ < r := by
    rintro μ ⟨i, rfl⟩ hlt η hη0 hη
    have hμ1 : altProjEigenvalues C₁ C₂ i ≤ 1 - ρ := by
      rcases altProjEigenvalues_eq_one_or_le_one_sub_gap C₁ C₂ i with heq | hle <;>
        [linarith; exact hle]
    have hpoly : (∑ s : Fin 2, (heavyBallWeights ρ s : ℂ) * η ^ s.1) *
        (altProjEigenvalues C₁ C₂ i : ℂ) = η ^ 2 := by
      have hm := congrArg (· * η) hη
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, CharP.cast_eq_zero, zero_add,
        Nat.cast_one, show (1 - 2 : ℤ) = -1 by norm_num, show (1 + 1 - 2 : ℤ) = 0 by norm_num,
        zpow_neg_one, zpow_zero, mul_one, pow_zero, pow_one] at hm ⊢
      field_simp [hη0] at hm ⊢; linear_combination hm
    exact lt_of_le_of_lt
      (heavyBall_quad_root_norm_le hρ0.le hρ1 (altProjEigenvalues_mem_Icc C₁ C₂ i).1 hμ1 hpoly) hr
  obtain ⟨C, hCpos, hC⟩ := lemma7_1_multistep_spectral_convergence C₁ C₂ (by omega)
    (heavyBallWeights ρ) hr0 hroots
  refine ⟨C, hCpos, fun x₀ k ↦ ⟨hC x₀ k, ?_⟩⟩
  rw [← show r ^ k = Real.exp ((Real.log r) * k) by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log hr0]]
  exact hC x₀ k

private lemma heavyBall_scalarSeq_bound {ρ μ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 - ρ) :
    ∀ k ≥ 1, |scalarSeq (heavyBallWeights ρ) μ k| ≤
      (2 * (k : ℝ) + 1) * (1 - Real.sqrt ρ) ^ (k - 1) := by
  set s := Real.sqrt ρ; set r0 := 1 - s; set α := μ / (1 + s); set β := μ * r0 / (1 + s)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg ρ; have hs2 : s ^ 2 = ρ := Real.sq_sqrt hρ0.le
  have hs1 : s ≤ 1 := by nlinarith
  have hr0_nn : 0 ≤ r0 := sub_nonneg.2 hs1; have hb_pos : 0 < 1 + s := by linarith
  have hα_nn : 0 ≤ α := div_nonneg hμ0 hb_pos.le
  have hα_le : α ≤ r0 := (div_le_iff₀ hb_pos).2 (by nlinarith [hs2])
  have hβ_nn : 0 ≤ β := div_nonneg (mul_nonneg hμ0 hr0_nn) hb_pos.le
  have hβ_le : β ≤ r0 ^ 2 := (div_le_iff₀ hb_pos).2 (by nlinarith [hs2])
  have hαβ : α ^ 2 ≤ β := by
    have hdiff : β - α ^ 2 = μ * ((1 - ρ) - μ) / (1 + s) ^ 2 := by
      simp only [α, β, r0]; field_simp [hb_pos.ne']; nlinarith [hs2]
    linarith [hdiff ▸ div_nonneg (mul_nonneg hμ0 (sub_nonneg.2 hμ1)) (sq_nonneg (1 + s))]
  let seq := scalarSeq (heavyBallWeights ρ) μ
  have hrec : ∀ m : ℕ, seq (m + 2) = 2 * α * seq (m + 1) - β * seq m := fun m ↦ by
    have h1 := scalarSeq_succ (by omega : 1 ≤ 2) (heavyBallWeights ρ) μ (by omega : 2 - 1 ≤ m + 1)
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, show m + 1 + 1 - 2 = m by omega,
      add_zero] at h1
    dsimp only [seq]; rw [h1, show heavyBallWeights ρ 0 = -(1 - s) / (1 + s) from rfl,
      show heavyBallWeights ρ 1 = 2 / (1 + s) from rfl]
    simp only [α, β, r0]; field_simp [hb_pos.ne']; ring
  let Q : ℕ → ℝ := fun m ↦ (seq (m + 1) - α * seq m) ^ 2 + (β - α ^ 2) * seq m ^ 2
  have hQ_eq : ∀ m : ℕ, Q m = β ^ m * Q 0 := fun m ↦ by
    induction m with
    | zero => simp | succ m ih => dsimp only [Q] at ih ⊢; rw [hrec m]; linear_combination β * ih
  have hQ0_le : Q 0 ≤ 2 := by
    dsimp only [Q, seq]; rw [scalarSeq_init _ _ (by omega : 0 < 2), scalarSeq_init _ _ (by omega)]
    have := hα_le.trans (by linarith : r0 ≤ 1); have := hβ_le.trans (by nlinarith : r0 ^ 2 ≤ 1)
    linarith
  have hdiff_le : ∀ m : ℕ, |seq (m + 1) - α * seq m| ≤ 2 * r0 ^ m := fun m ↦ by
    have h1 : (seq (m + 1) - α * seq m) ^ 2 ≤ Q m := by
      dsimp only [Q]; nlinarith [sq_nonneg (seq m)]
    have hβm : β ^ m ≤ (r0 ^ m) ^ 2 := by
      rw [← pow_mul, mul_comm m 2, pow_mul]; exact pow_le_pow_left₀ hβ_nn hβ_le m
    have hQ0_nn : 0 ≤ Q 0 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.2 hαβ) (sq_nonneg _))
    have h2 : Q m ≤ 4 * (r0 ^ m) ^ 2 := by
      rw [hQ_eq]; nlinarith [pow_nonneg hβ_nn m, sq_nonneg (r0 ^ m)]
    exact abs_le.2 (abs_le_of_sq_le_sq'
      (by linarith [show 4 * (r0 ^ m) ^ 2 = (2 * r0 ^ m) ^ 2 by ring]) (by positivity))
  intro k hk; induction k, hk using Nat.le_induction with
  | base =>
    rw [show scalarSeq (heavyBallWeights ρ) μ 1 = 1 from scalarSeq_init _ _ (by omega), abs_one]
    norm_num
  | succ k hk ih =>
    calc |seq (k + 1)| = |α * seq k + (seq (k + 1) - α * seq k)| := by ring_nf
      _ ≤ r0 * ((2 * (k : ℝ) + 1) * r0 ^ (k - 1)) + 2 * r0 ^ k := by
        refine (abs_add_le _ _).trans (add_le_add ?_ (hdiff_le k))
        rw [abs_mul, abs_of_nonneg hα_nn]; exact mul_le_mul hα_le ih (abs_nonneg _) hr0_nn
      _ = (2 * ((k + 1 : ℕ) : ℝ) + 1) * r0 ^ k := by
        rw [show r0 * ((2 * (k : ℝ) + 1) * r0 ^ (k - 1)) = (2 * (k : ℝ) + 1) *
          (r0 ^ (k - 1) * r0) by ring, ← pow_succ, Nat.sub_add_cancel hk]; push_cast; ring

/-- Non-asymptotic Jordan-block heavy-ball rate:
for `k ≥ 2`, `‖r(x^{(k)})‖ ≤ 6 k (1 - √ρ)^{k - 2} ‖x₀‖`, and for `ρ < 1`,
`∃ C > 0, ∀ x₀ k, ‖r(x^{(k)})‖ ≤ C (1 + k) (1 - √ρ)^k ‖x₀‖`. -/
theorem theorem7_2_heavyBall_nonasymptotic {n : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    let ρ := altProjConditionGap C₁ C₂
    (∀ (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ}, 2 ≤ k →
      ‖altProjResidual C₁ C₂ (altProjSeq C₁ C₂ (heavyBallWeights ρ) x₀ k)‖ ≤
        6 * (k : ℝ) * (1 - Real.sqrt ρ) ^ (k - 2) * ‖x₀‖) ∧
    (ρ < 1 → ∃ C > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ),
      ‖altProjResidual C₁ C₂ (altProjSeq C₁ C₂ (heavyBallWeights ρ) x₀ k)‖ ≤
        C * (1 + (k : ℝ)) * (1 - Real.sqrt ρ) ^ k * ‖x₀‖) := by
  intro ρ; have hρ0 := altProjConditionGap_pos C₁ C₂; have hρ1 := altProjConditionGap_le_one C₁ C₂
  have hs0 : 0 ≤ Real.sqrt ρ := Real.sqrt_nonneg ρ
  have hs1 : Real.sqrt ρ ≤ 1 := by nlinarith [Real.sq_sqrt hρ0.le]
  have hr0_nn : 0 ≤ 1 - Real.sqrt ρ := sub_nonneg.2 hs1
  have hmain : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ}, 2 ≤ k →
      ‖altProjResidual C₁ C₂ (altProjSeq C₁ C₂ (heavyBallWeights ρ) x₀ k)‖ ≤
        6 * (k : ℝ) * (1 - Real.sqrt ρ) ^ (k - 2) * ‖x₀‖ := by
    intro x₀ k hk
    rw [altProjResidual_altProjSeq_expand C₁ C₂ (by omega : 1 ≤ 2) (heavyBallWeights ρ) x₀ hk]
    refine altProjResidual_weighted_sq_le C₁ C₂ x₀ _ (by positivity) fun i hi ↦ ?_
    have hμ0 := (altProjEigenvalues_mem_Icc C₁ C₂ i).1
    have hμ1 : altProjEigenvalues C₁ C₂ i ≤ 1 - ρ := by
      rcases altProjEigenvalues_eq_one_or_le_one_sub_gap C₁ C₂ i with heq | hle <;>
        [linarith; exact hle]
    have hξ0 : |heavyBallWeights ρ 0| ≤ 1 - Real.sqrt ρ := by
      rw [show heavyBallWeights ρ 0 = -(1 - Real.sqrt ρ) / (1 + Real.sqrt ρ) from rfl,
        abs_div, abs_neg, abs_of_nonneg hr0_nn, abs_of_pos (by linarith)]
      exact div_le_self hr0_nn (by linarith)
    have hξ1 : |heavyBallWeights ρ 1| ≤ 2 := by
      rw [show heavyBallWeights ρ 1 = 2 / (1 + Real.sqrt ρ) from rfl,
        abs_div, abs_of_pos (by norm_num), abs_of_pos (by linarith)]
      exact div_le_self (by norm_num) (by linarith)
    have hbd1 : |heavyBallWeights ρ 1 * scalarSeq (heavyBallWeights ρ)
        (altProjEigenvalues C₁ C₂ i) (k - 1)| ≤
        (4 * (k : ℝ) - 2) * (1 - Real.sqrt ρ) ^ (k - 2) := by
      rw [abs_mul]; have hs := heavyBall_scalarSeq_bound hρ0 hρ1 hμ0 hμ1 (k - 1) (by omega)
      rw [show k - 1 - 1 = k - 2 by omega] at hs
      refine (mul_le_mul hξ1 hs (abs_nonneg _) (by positivity)).trans_eq ?_
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
    have hbd0 : |heavyBallWeights ρ 0 * scalarSeq (heavyBallWeights ρ)
        (altProjEigenvalues C₁ C₂ i) (k - 2)| ≤
        (2 * (k : ℝ) + 2) * (1 - Real.sqrt ρ) ^ (k - 2) := by
      rw [abs_mul]; rcases eq_or_lt_of_le hk with rfl | hk3
      · rw [show scalarSeq (heavyBallWeights ρ) (altProjEigenvalues C₁ C₂ i) (2 - 2) = 1 from
          scalarSeq_init _ _ (by omega), abs_one, mul_one]
        nlinarith [show |heavyBallWeights ρ 0| ≤ 1 from hξ0.trans (by linarith),
          show (1 - Real.sqrt ρ) ^ (2 - 2) = 1 by norm_num]
      · have hs := heavyBall_scalarSeq_bound hρ0 hρ1 hμ0 hμ1 (k - 2) (by omega)
        have hstep := mul_le_mul hξ0 hs (abs_nonneg _) hr0_nn
        rw [show (1 - Real.sqrt ρ) * ((2 * ((k - 2 : ℕ) : ℝ) + 1) *
            (1 - Real.sqrt ρ) ^ (k - 2 - 1)) = (2 * ((k - 2 : ℕ) : ℝ) + 1) *
            ((1 - Real.sqrt ρ) ^ (k - 2 - 1) * (1 - Real.sqrt ρ)) by ring,
          ← pow_succ, Nat.sub_add_cancel (by omega)] at hstep
        refine hstep.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0_nn _))
        rw [Nat.cast_sub (by omega : 2 ≤ k)]; push_cast; linarith
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero,
      show k - 2 + 1 = k - 1 by omega]
    exact (abs_add_le _ _).trans ((add_le_add hbd0 hbd1).trans_eq (by ring))
  refine ⟨hmain, fun hρ_lt ↦ ?_⟩
  have hr0_pos : 0 < 1 - Real.sqrt ρ := by
    have : Real.sqrt ρ < 1 := by nlinarith [Real.sq_sqrt hρ0.le]
    linarith
  refine ⟨6 / (1 - Real.sqrt ρ) ^ 2, by positivity, fun x₀ k ↦ ?_⟩
  rcases lt_or_ge k 2 with hk2 | hk2
  · rw [altProjSeq_init C₁ C₂ _ x₀ hk2]
    have h1 : 1 ≤ (1 - Real.sqrt ρ) ^ k / (1 - Real.sqrt ρ) ^ 2 :=
      (one_le_div (sq_pos_of_pos hr0_pos)).2
        (pow_le_pow_of_le_one hr0_pos.le (by linarith) (by omega : k ≤ 2))
    have hC_ge : 2 ≤ 6 / (1 - Real.sqrt ρ) ^ 2 * (1 + (k : ℝ)) * (1 - Real.sqrt ρ) ^ k := by
      have : (1 : ℝ) ≤ 1 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith [div_nonneg (pow_nonneg hr0_pos.le k) (sq_nonneg (1 - Real.sqrt ρ)),
        show 6 / (1 - Real.sqrt ρ) ^ 2 * (1 + (k : ℝ)) * (1 - Real.sqrt ρ) ^ k =
          (1 + (k : ℝ)) * (6 * ((1 - Real.sqrt ρ) ^ k / (1 - Real.sqrt ρ) ^ 2)) by ring]
    exact (norm_altProjResidual_le_two_mul C₁ C₂ x₀).trans
      (mul_le_mul_of_nonneg_right hC_ge (norm_nonneg _))
  · refine (hmain x₀ hk2).trans ?_
    rw [show (1 - Real.sqrt ρ) ^ (k - 2) = (1 - Real.sqrt ρ) ^ k / (1 - Real.sqrt ρ) ^ 2 by
      rw [eq_div_iff (pow_ne_zero 2 hr0_pos.ne'), ← pow_add, Nat.sub_add_cancel hk2]]
    exact (by gcongr; linarith :
      6 * (k : ℝ) * ((1 - Real.sqrt ρ) ^ k / (1 - Real.sqrt ρ) ^ 2) * ‖x₀‖ ≤
        6 * (1 + (k : ℝ)) * ((1 - Real.sqrt ρ) ^ k / (1 - Real.sqrt ρ) ^ 2) * ‖x₀‖).trans_eq
      (by ring)

end HeavyBallAltProj

/-! ### Intended-Domain Subspace Witnesses and Errata Counterexamples -/

section WitnessesAndErrata

/-- Unit vector `(cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitVec2D (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- One-dimensional subspace spanned by `unitVec2D θ` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def lineSpan2D (θ : ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℝ {unitVec2D θ}

private lemma norm_unitVec2D (θ : ℝ) : ‖unitVec2D θ‖ = 1 := by
  have hsq : ‖unitVec2D θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [unitVec2D]
  nlinarith [norm_nonneg (unitVec2D θ)]

private lemma inner_unitVec2D (θ₁ θ₂ : ℝ) :
    ⟪unitVec2D θ₁, unitVec2D θ₂⟫ = Real.cos θ₁ * Real.cos θ₂ + Real.sin θ₁ * Real.sin θ₂ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, unitVec2D, mul_comm]

private lemma projMap_span_orthonormal {n m : ℕ} {w : Fin m → EuclideanSpace ℝ (Fin n)}
    (hw : Orthonormal ℝ w) (x : EuclideanSpace ℝ (Fin n)) :
    projMap (Submodule.span ℝ (Set.range w)) x = ∑ i, ⟪x, w i⟫ • w i := by
  rw [projMap_apply]
  let S := Submodule.span ℝ (Set.range w); let p := S.starProjection x
  let q := ∑ i, ⟪x, w i⟫ • w i
  have hpq : p - q ∈ S := S.sub_mem (S.starProjection_apply_mem x)
    (S.sum_mem fun i _ ↦ S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩))
  have h1 : ⟪p - q, x - p⟫ = 0 :=
    (S.mem_orthogonal _).1 (S.sub_starProjection_mem_orthogonal x) _ hpq
  have hwq : ∀ i, ⟪w i, x - q⟫ = 0 := fun i ↦ by
    rw [inner_sub_right, inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hw.1 i, one_pow, mul_one,
        real_inner_comm, sub_self]
    · exact fun j _ hj ↦ by rw [real_inner_smul_right, hw.2 hj.symm, mul_zero]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  have h2 : ⟪p - q, x - q⟫ = 0 := by
    have hz : ∀ z ∈ S, ⟪z, x - q⟫ = 0 := fun z hz ↦ by
      induction hz using Submodule.span_induction with
      | mem _ hy => rcases hy with ⟨i, rfl⟩; exact hwq i
      | zero => simp
      | add _ _ _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
      | smul _ _ _ hu => rw [real_inner_smul_left, hu, mul_zero]
    exact hz (p - q) hpq
  have hd : ⟪p - q, x - q⟫ - ⟪p - q, x - p⟫ = 0 := by rw [h2, h1, sub_self]
  rw [← inner_sub_right, show x - q - (x - p) = p - q by abel] at hd
  exact sub_eq_zero.1 (inner_self_eq_zero.1 hd)

private lemma projMap_lineSpan2D (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    projMap (lineSpan2D θ) x = ⟪x, unitVec2D θ⟫ • unitVec2D θ := by
  let w : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ unitVec2D θ
  have hw : Orthonormal ℝ w :=
    ⟨fun _ ↦ norm_unitVec2D θ, fun i j h ↦ absurd (Subsingleton.elim i j) h⟩
  rw [show lineSpan2D θ = Submodule.span ℝ (Set.range w) by simp [lineSpan2D, w]]
  simpa [w] using projMap_span_orthonormal hw x

private lemma range_eigenvalues_lineSpan2D (θ : ℝ) :
    Set.range (altProjEigenvalues (lineSpan2D 0) (lineSpan2D θ)) = {Real.cos θ ^ 2} := by
  let u : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ unitVec2D 0
  have hu0 : unitVec2D 0 ≠ 0 := fun h ↦ by
    have := norm_unitVec2D 0; rw [h, norm_zero] at this; norm_num at this
  have hu_orth : Orthonormal ℝ u :=
    ⟨fun _ ↦ norm_unitVec2D 0, fun i j h ↦ absurd (Subsingleton.elim i j) h⟩
  have heig : ∀ j : Fin 1, altProjOp (lineSpan2D 0) (lineSpan2D θ) (u j) =
      (Real.cos θ ^ 2) • u j := fun _ ↦ by
    rw [altProjOp_apply, ← projMap_apply, ← projMap_apply, projMap_lineSpan2D, projMap_lineSpan2D,
      real_inner_smul_left, inner_unitVec2D, inner_unitVec2D]
    simp [Real.cos_zero, Real.sin_zero, pow_two]; rfl
  have hfr : Module.finrank ℝ (lineSpan2D 0) = 1 := by
    dsimp [lineSpan2D]; exact finrank_span_singleton hu0
  have hum : ∀ j : Fin 1, u j ∈ lineSpan2D 0 := fun _ ↦ by
    dsimp [lineSpan2D, u]; exact Submodule.subset_span rfl
  rw [range_altProjEigenvalues_eq_of_orthonormal _ _ hfr hum hu_orth heig]; ext r; simp

private lemma conditionGap_lineSpan2D {θ : ℝ} (hcos : Real.cos θ ^ 2 < 1) :
    altProjConditionGap (lineSpan2D 0) (lineSpan2D θ) = 1 - Real.cos θ ^ 2 :=
  altProjConditionGap_eq_of_set (by rw [range_eigenvalues_lineSpan2D]; rfl) hcos fun i ↦ by
    have hm : altProjEigenvalues (lineSpan2D 0) (lineSpan2D θ) i ∈
        Set.range (altProjEigenvalues (lineSpan2D 0) (lineSpan2D θ)) := ⟨i, rfl⟩
    rw [range_eigenvalues_lineSpan2D] at hm; exact Or.inr hm.le

/-- Intended-domain 2D subspace benchmarks (`θ = π/3` with `ρ = 3/4` and `θ = π/6` with
`ρ = 1/4`) instantiating `vanillaAltProj_residual_bound` and `theorem7_2_heavyBall_asymptotic`. -/
theorem witness_2D_subspace_benchmarks :
    let C₁ := lineSpan2D 0
    let C₂ := lineSpan2D (Real.pi / 3)
    let C₃ := lineSpan2D (Real.pi / 6)
    altProjConditionGap C₁ C₂ = 3 / 4 ∧ altProjConditionGap C₁ C₃ = 1 / 4 ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin 2)) {k : ℕ}, 1 ≤ k →
        ‖altProjResidual C₁ C₂ ((altProjOp C₁ C₂ ^ k) x₀)‖ ≤ (1 / 4 : ℝ) ^ (k - 1) * ‖x₀‖) ∧
      (∃ C > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ),
        ‖altProjResidual C₁ C₃ (altProjSeq C₁ C₃ (heavyBallWeights (1 / 4)) x₀ k)‖ ≤
          C * (3 / 5 : ℝ) ^ k * ‖x₀‖) := by
  intro C₁ C₂ C₃
  have hg2 : altProjConditionGap C₁ C₂ = 3 / 4 := by
    rw [show C₁ = lineSpan2D 0 from rfl, show C₂ = lineSpan2D (Real.pi / 3) from rfl,
      conditionGap_lineSpan2D (by rw [Real.cos_pi_div_three]; norm_num), Real.cos_pi_div_three]
    norm_num
  have hg3 : altProjConditionGap C₁ C₃ = 1 / 4 := by
    have hs3 : Real.cos (Real.pi / 6) ^ 2 < 1 := by
      rw [Real.cos_pi_div_six]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [show C₁ = lineSpan2D 0 from rfl, show C₃ = lineSpan2D (Real.pi / 6) from rfl,
      conditionGap_lineSpan2D hs3, Real.cos_pi_div_six]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hr_lt : 1 - Real.sqrt (altProjConditionGap C₁ C₃) < 3 / 5 := by
    rw [hg3, one_div, Real.sqrt_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hg2, hg3, fun x₀ k hk ↦ ?_, ?_⟩
  · have h := (vanillaAltProj_residual_bound C₁ C₂ x₀ hk).1
    rw [hg2, show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num] at h; exact h
  · obtain ⟨C, hC, hbd⟩ := theorem7_2_heavyBall_asymptotic C₁ C₃ hr_lt
    exact ⟨C, hC, fun x₀ k ↦ by simpa [hg3] using (hbd x₀ k).1⟩

/-- Counterexample showing `min_{λ ≠ 0} (1 - λ)` collapses to `0` when `C₁ ⊓ C₂ ≠ ⊥`. -/
theorem counterexample_conditionGap_nonzero_eig_line24 :
    let C₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ⊤
    let C₂ := lineSpan2D 0
    C₁ ⊓ C₂ ≠ ⊥ ∧ (1 : ℝ) ∈ Set.range (altProjEigenvalues C₁ C₂) ∧ (1 : ℝ) ≠ 0 ∧
      (1 : ℝ) - 1 = 0 ∧ altProjConditionGap C₁ C₂ = 1 := by
  intro C₁ C₂
  have hu0 : unitVec2D 0 ∈ C₁ ⊓ C₂ :=
    ⟨Submodule.mem_top, by dsimp [C₂, lineSpan2D]; exact Submodule.subset_span rfl⟩
  have hne : C₁ ⊓ C₂ ≠ ⊥ := fun h ↦ by
    have := norm_unitVec2D 0; rw [h, Submodule.mem_bot] at hu0; rw [hu0, norm_zero] at this
    norm_num at this
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![unitVec2D 0, unitVec2D (Real.pi / 2)]
  have hu_orth : Orthonormal ℝ u := ⟨fun i ↦ by fin_cases i <;> exact norm_unitVec2D _,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [u, inner_unitVec2D] at hij ⊢⟩
  have heig : ∀ j : Fin 2, altProjOp C₁ C₂ (u j) = (![1, 0] : Fin 2 → ℝ) j • u j := fun j ↦ by
    have htop : ∀ x, projMap C₁ x = x := fun x ↦ by
      rw [projMap_apply]; exact Submodule.starProjection_eq_self_iff.2 (by simp [C₁])
    rw [altProjOp_apply, ← projMap_apply, ← projMap_apply, projMap_lineSpan2D, htop]
    fin_cases j <;> simp [u, inner_unitVec2D]; simp [norm_unitVec2D]
  have hrange := range_altProjEigenvalues_eq_of_orthonormal C₁ C₂ (by simp [C₁])
    (fun _ ↦ Submodule.mem_top) hu_orth heig
  have hgap : altProjConditionGap C₁ C₂ = 1 := by
    rw [← sub_zero (1 : ℝ)]
    refine altProjConditionGap_eq_of_set (by rw [hrange]; exact ⟨1, by simp⟩) zero_lt_one fun i ↦ ?_
    have hm : altProjEigenvalues C₁ C₂ i ∈ Set.range (altProjEigenvalues C₁ C₂) := ⟨i, rfl⟩
    rw [hrange, Set.mem_range] at hm; rcases hm with ⟨j, hj⟩; fin_cases j <;> simp_all
  refine ⟨hne, ?_, one_ne_zero, sub_self 1, hgap⟩; rw [hrange]; exact ⟨0, by simp⟩

/-- 4D two-eigenvalue witness (`λ ∈ {1/4, 3/4}`, `ρ = 1/4`) showing the vanilla residual bound
`‖r(x^{(k)})‖ ≤ ρ (1 - ρ)^k ‖x₀‖` with leading prefactor `ρ` fails at `k = 0`. -/
theorem counterexample_vanilla_prefactor_line28 :
    let u₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, 0, 0]
    let u₁ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 0, 1, 0]
    let v₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2, 0, 0]
    let v₁ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 0, Real.sqrt 3 / 2, 1 / 2]
    let C₁ := Submodule.span ℝ {u₀, u₁}; let C₂ := Submodule.span ℝ {v₀, v₁}
    Set.range (altProjEigenvalues C₁ C₂) = {1 / 4, 3 / 4} ∧ altProjConditionGap C₁ C₂ = 1 / 4 ∧
      u₀ ∈ C₁ ∧ ‖u₀‖ = 1 ∧
      ‖altProjResidual C₁ C₂ ((altProjOp C₁ C₂ ^ 0) u₀)‖ >
        altProjConditionGap C₁ C₂ * (1 - altProjConditionGap C₁ C₂) ^ 0 * ‖u₀‖ := by
  intro u₀ u₁ v₀ v₁ C₁ C₂
  have norm4 : ∀ (a b c d : ℝ), a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 →
      ‖(WithLp.toLp 2 ![a, b, c, d] : EuclideanSpace ℝ (Fin 4))‖ = 1 := fun a b c d h ↦ by
    have hsq : ‖(WithLp.toLp 2 ![a, b, c, d] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]; simpa using h
    nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b, c, d] : EuclideanSpace ℝ (Fin 4))]
  have hu0n : ‖u₀‖ = 1 := norm4 1 0 0 0 (by norm_num)
  have hu1n : ‖u₁‖ = 1 := norm4 0 0 1 0 (by norm_num)
  have hv0n : ‖v₀‖ = 1 := norm4 _ _ 0 0 (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])
  have hv1n : ‖v₁‖ = 1 := norm4 0 0 _ _ (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])
  let u : Fin 2 → EuclideanSpace ℝ (Fin 4) := ![u₀, u₁]
  let v : Fin 2 → EuclideanSpace ℝ (Fin 4) := ![v₀, v₁]
  have hu_orth : Orthonormal ℝ u := ⟨fun i ↦ by fin_cases i <;> [exact hu0n; exact hu1n],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [PiLp.inner_apply, Fin.sum_univ_four,
      u, u₀, u₁] at hij ⊢⟩
  have hv_orth : Orthonormal ℝ v := ⟨fun i ↦ by fin_cases i <;> [exact hv0n; exact hv1n],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [PiLp.inner_apply, Fin.sum_univ_four,
      v, v₀, v₁] at hij ⊢⟩
  have hC1 : C₁ = Submodule.span ℝ (Set.range u) := by dsimp [C₁]; congr 1; ext x; simp [u]; tauto
  have hC2 : C₂ = Submodule.span ℝ (Set.range v) := by dsimp [C₂]; congr 1; ext x; simp [v]; tauto
  have hop0 : altProjOp C₁ C₂ u₀ = (1 / 4 : ℝ) • u₀ := by
    rw [altProjOp_apply, ← projMap_apply, ← projMap_apply, hC2, projMap_span_orthonormal hv_orth,
      hC1, projMap_span_orthonormal hu_orth]
    ext k; fin_cases k <;>
      simp [Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_four, u, v, u₀, u₁, v₀, v₁]
    norm_num
  have hop1 : altProjOp C₁ C₂ u₁ = (3 / 4 : ℝ) • u₁ := by
    rw [altProjOp_apply, ← projMap_apply, ← projMap_apply, hC2, projMap_span_orthonormal hv_orth,
      hC1, projMap_span_orthonormal hu_orth]
    ext k; fin_cases k <;>
      simp [Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_four, u, v, u₀, u₁, v₀, v₁]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  let d : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  have hfr : Module.finrank ℝ C₁ = 2 := by
    rw [hC1, finrank_span_eq_card hu_orth.linearIndependent, Fintype.card_fin]
  have hrange : Set.range (altProjEigenvalues C₁ C₂) = {1 / 4, 3 / 4} := by
    rw [range_altProjEigenvalues_eq_of_orthonormal C₁ C₂ hfr (fun i ↦ by
      fin_cases i
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
      hu_orth (d := d) (fun i ↦ by fin_cases i <;> [exact hop0; exact hop1])]
    ext r; simp [d]; tauto
  have hgap : altProjConditionGap C₁ C₂ = 1 / 4 := by
    rw [show (1 / 4 : ℝ) = 1 - 3 / 4 by norm_num]
    refine altProjConditionGap_eq_of_set (by rw [hrange]; simp) (by norm_num) fun i ↦ ?_
    have hm : altProjEigenvalues C₁ C₂ i ∈ Set.range (altProjEigenvalues C₁ C₂) := ⟨i, rfl⟩
    rw [hrange] at hm; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with h | h <;> exact Or.inr (by linarith)
  refine ⟨hrange, hgap, Submodule.subset_span (Set.mem_insert _ _), hu0n, ?_⟩
  rw [hgap, pow_zero, one_apply_eq_self, altProjResidual_def, hop0]
  nth_rw 1 [← one_smul ℝ u₀]; rw [← sub_smul, norm_smul, hu0n, mul_one]; norm_num

/-- Counterexample showing weights `((-ρ + √ρ)/(1 - ρ), (1 - √ρ)/(1 - ρ))` at `ρ = 1/4` give
`(1/3, 2/3)`, whose characteristic equation at `μ = 3/4` has root
`(1 + √5)/4 > 3/4 > 1 - √(1/4)`. -/
theorem counterexample_theorem7_2_eq177_weights :
    let ρ : ℝ := 1 / 4; let w₀ := (-ρ + Real.sqrt ρ) / (1 - ρ)
    let w₁ := (1 - Real.sqrt ρ) / (1 - ρ); let η : ℂ := ((1 + Real.sqrt 5) / 4 : ℝ)
    w₀ = 1 / 3 ∧ w₁ = 2 / 3 ∧ ((w₀ : ℂ) + (w₁ : ℂ) * η) * (3 / 4 : ℂ) = η ^ 2 ∧
      1 - Real.sqrt ρ < 3 / 4 ∧ (3 / 4 : ℝ) < ‖η‖ := by
  intro ρ w₀ w₁ η
  have hs4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [one_div, Real.sqrt_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hw0 : w₀ = 1 / 3 := by dsimp [w₀, ρ]; rw [hs4]; norm_num
  have hw1 : w₁ = 2 / 3 := by dsimp [w₁, ρ]; rw [hs4]; norm_num
  refine ⟨hw0, hw1, ?_, by dsimp [ρ]; rw [hs4]; norm_num, ?_⟩
  · have hre : (w₀ + w₁ * ((1 + Real.sqrt 5) / 4)) * (3 / 4) = ((1 + Real.sqrt 5) / 4) ^ 2 := by
      rw [hw0, hw1]; ring_nf; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    simpa [η, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
      using congrArg ((↑) : ℝ → ℂ) hre
  · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]

/-- Counterexample on `C₁ = span{e₀}, C₂ = lineSpan2D (π/6)` (`ρ = 1/4`): the repaired heavy-ball
sequence achieves `‖r(x^{(k)})‖ = (k + 1) / (4 * 2^k)`, refuting `O((1 - √ρ)^k)` without
`(1 + c k)`; also `heavyBallWeights (3/4) ≠ ![-1/3, 4/3]`. -/
theorem counterexample_theorem7_2_eq181_missing_prefactor :
    let C₁ := lineSpan2D 0; let C₂ := lineSpan2D (Real.pi / 6); let x₀ := unitVec2D 0
    (∀ k : ℕ, ‖altProjResidual C₁ C₂ (altProjSeq C₁ C₂ (heavyBallWeights (1 / 4)) x₀ k)‖ =
      ((k : ℝ) + 1) / (4 * 2 ^ k)) ∧
    (∀ C : ℝ, ∃ k : ℕ,
      ‖altProjResidual C₁ C₂ (altProjSeq C₁ C₂ (heavyBallWeights (1 / 4)) x₀ k)‖ >
        C * (1 - Real.sqrt (1 / 4)) ^ k * ‖x₀‖) ∧
    heavyBallWeights (3 / 4) ≠ ![-1 / 3, 4 / 3] := by
  intro C₁ C₂ x₀
  have hop : altProjOp C₁ C₂ x₀ = (3 / 4 : ℝ) • x₀ := by
    rw [show C₁ = lineSpan2D 0 from rfl, show C₂ = lineSpan2D (Real.pi / 6) from rfl,
      show x₀ = unitVec2D 0 from rfl, altProjOp_apply, ← projMap_apply, ← projMap_apply,
      projMap_lineSpan2D, projMap_lineSpan2D, real_inner_smul_left, inner_unitVec2D,
      inner_unitVec2D]
    simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_six, mul_one, mul_zero, zero_mul,
      add_zero]
    congr 1; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hseq : ∀ k : ℕ, altProjSeq C₁ C₂ (heavyBallWeights (1 / 4)) x₀ k =
      (((k : ℝ) + 1) / 2 ^ k) • x₀ := by
    intro k; induction k using Nat.strong_induction_on with | ind k ih =>
      rcases lt_or_ge k 2 with hk | hk
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hk) with rfl | hk0
        · rw [altProjSeq_init _ _ _ _ (by omega)]; norm_num
        · rw [show k = 0 by omega, altProjSeq_init _ _ _ _ (by omega)]; norm_num
      · obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hk; subst hp
        have hstep := altProjSeq_succ C₁ C₂ (heavyBallWeights (1 / 4)) x₀ (by omega)
          (k := p + 1) (by omega)
        conv_lhs => rw [show 2 + p = (p + 1) + 1 by ring, hstep]
        rw [multistepMix_def, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero,
          show p + 1 + 1 - 2 = p by omega, ih p (by omega), ih (p + 1) (by omega),
          heavyBallWeights_quarter_eq_bdf2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul, ← add_smul, map_smul, hop]
        congr 1; push_cast; field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  have hres : ∀ k : ℕ, ‖altProjResidual C₁ C₂ (altProjSeq C₁ C₂ (heavyBallWeights (1 / 4)) x₀ k)‖ =
      ((k : ℝ) + 1) / (4 * 2 ^ k) := fun k ↦ by
    rw [hseq k, altProjResidual_def, map_smul, hop, smul_smul, ← sub_smul, norm_smul,
      show ‖x₀‖ = 1 from norm_unitVec2D 0, mul_one, Real.norm_of_nonneg (by
        have : (0 : ℝ) ≤ ((k : ℝ) + 1) / 2 ^ k := by positivity
        linarith [show ((k : ℝ) + 1) / 2 ^ k - 3 / 4 * (((k : ℝ) + 1) / 2 ^ k) =
          1 / 4 * (((k : ℝ) + 1) / 2 ^ k) by ring])]
    ring
  refine ⟨hres, fun C ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨k, hk⟩ := exists_nat_gt (4 * C); refine ⟨k, ?_⟩
    rw [hres k, show ‖x₀‖ = 1 from norm_unitVec2D 0, mul_one, show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
      rw [one_div, Real.sqrt_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num, show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, gt_iff_lt]
    calc C * (2 ^ k)⁻¹ = (C * 4) / (4 * 2 ^ k) := by
          field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]
      _ < ((k : ℝ) + 1) / (4 * 2 ^ k) := div_lt_div_of_pos_right (by linarith) (by positivity)
  · have h1 := congrArg (· 1) h
    simp only [heavyBallWeights, heavyBallXi2, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    have hmul := congrArg (· * (1 + Real.sqrt (3 / 4 : ℝ))) h1
    have hp : 0 < 1 + Real.sqrt (3 / 4 : ℝ) := by positivity
    field_simp [hp.ne'] at hmul
    have hsq : Real.sqrt (3 / 4 : ℝ) = 1 / 2 := by linarith
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4); rw [hsq] at this; norm_num at this

end WitnessesAndErrata

end Papers.arxiv_2501_08146
