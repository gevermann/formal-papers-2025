module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josefa Caballero, Hanna
   Okrasińska-Płociniczak, Łukasz Płociniczak, Kishin Sadarangani, "Functional equation arising
   in behavioral sciences: solvability and collocation scheme in Hölder spaces",
   arXiv:2502.15324, https://arxiv.org/abs/2502.15324, DOI:
   https://doi.org/10.1016/j.apnum.2025.02.010. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2502_15324.Collocation

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Topology.MetricSpace.Holder

/-!
# Uniform-Norm Shell Envelope and Convergence Rates for Collocation

Continues Section 4 of *Functional equation arising in behavioral sciences: solvability and
collocation scheme in Hölder spaces* (`arXiv:2502.15324`), proving the dyadic/geometric shell
envelope lemma and uniform-norm convergence bounds for the piecewise linear collocation scheme:

1. **Dyadic/geometric shell envelope and repaired uniform convergence**:
   `supNorm_le_of_shell_bound`, `supNorm_le_log_of_eq_add_projOp_nonlocalOp`,
   `supNorm_sub_collocationApprox_le_log_k0`, `supNorm_sub_collocationApprox_le_log_k1`,
   `supNorm_sub_collocationApprox_le_of_lt_exponent_k0`, and
   `supNorm_sub_collocationApprox_le_of_lt_exponent_k1`.
2. **Concrete witness**: `inhabited_collocation_witness` verifies collocation contraction, unique
   solvability, and convergence on `γ = 1 / 2` with `bubbleC1Interval`.

## Source correspondence & errata

Corresponds to `\label{thm:Convergence}` of `collocationHolder.tex`:
* `\label{thm:Convergence}` bounds `|f(t_i) - f_h(t)|` by `\|f - f_h\|_\gamma h^\gamma` as if
  `f(t_i) = f_h(t_i)`, whereas collocation satisfies `f_h(t_i) = T f_h(t_i) + k(t_i)`. Formalized
  here via `supNorm_le_of_shell_bound`: `(1 + \log N) N^{-\gamma}` /
  `(1 + \log N) N^{-(1 + \gamma)}` at `β = γ`, and log-free `N^{-\gamma}` /
  `N^{-(1 + \gamma)}` whenever `β > γ`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2502_15324

open Filter Metric Set Topology
open scoped NNReal

/-! ### 3. Dyadic/Geometric Scale Envelope and Repaired Uniform Convergence -/

section ShellEnvelopeAndUniformConvergence

private lemma norm_boundary_ge_one {γ : ℝ≥0} {φ : HolderInterval γ 0 1}
    (hφ : φ ∈ boundarySet γ 0 1 zero_le_one) : 1 ≤ ‖φ‖ := by
  have hd := φ.holderWith.dist_le
    ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  simp only [Real.dist_eq, Subtype.dist_eq, hφ.2, hφ.1, sub_zero, abs_one, Real.one_rpow,
    mul_one] at hd
  rwa [← HolderInterval.seminorm_def, ← norm_eq_seminorm_of_mem_boundarySet hφ] at hd

private lemma rpow_nat_pow_comm {x : ℝ} (hx : 0 ≤ x) (y : ℝ) (n : ℕ) :
    (x ^ n) ^ y = (x ^ y) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.mul_rpow (pow_nonneg hx n) hx, ih, pow_succ]

private lemma shell_contraction_bounds {γ : ℝ≥0} (hγ_lt : γ < 1)
    {φ : HolderInterval γ 0 1} {φ₁ φ₂ : HolderInterval 1 0 1}
    (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    (hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) <
      (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))⁻¹) :
    let q := max φ₁.seminorm φ₂.seminorm
    q < 1 / 4 ∧ ∀ m : ℕ, ‖φ‖ * ((3 / 2 : ℝ) * (q * ((3 / 2 : ℝ) * q) ^ m)) ^ (γ : ℝ) <
      (3 / 8 : ℝ) ^ (m + 1) := by
  intro q
  have hinv : (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))⁻¹ < 1 / 2 := by
    have h2pow : (1 : ℝ) < (2 : ℝ) ^ (1 - (γ : ℝ)) :=
      Real.one_lt_rpow (by norm_num) (sub_pos.mpr (by exact_mod_cast hγ_lt))
    rw [one_div, inv_lt_inv₀ (by positivity) (by norm_num)]; linarith
  have hφ1_sem : ‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = φ₁.seminorm := by
    rw [HolderInterval.norm_eq_abs_left_add_seminorm zero_le_one, abs_of_nonneg (hφ₁ _).1,
      add_sub_cancel_left]
  have hφ2_sem : ‖φ₂‖ = φ₂.seminorm := by
    rw [HolderInterval.norm_eq_abs_left_add_seminorm zero_le_one, hφ₂_zero, abs_zero, zero_add]
  have hq0 : 0 ≤ q := le_max_of_le_left φ₁.seminorm_nonneg
  have hq_pow : q ^ (γ : ℝ) ≤ φ₂.seminorm ^ (γ : ℝ) + φ₁.seminorm ^ (γ : ℝ) := by
    dsimp only [q]; rcases le_total φ₁.seminorm φ₂.seminorm with h12 | h21
    · rw [max_eq_right h12]; exact le_add_of_nonneg_right (Real.rpow_nonneg φ₁.seminorm_nonneg _)
    · rw [max_eq_left h21]; exact le_add_of_nonneg_left (Real.rpow_nonneg φ₂.seminorm_nonneg _)
  have hcontr' : 2 * ‖φ‖ * (φ₂.seminorm ^ (γ : ℝ) + φ₁.seminorm ^ (γ : ℝ)) < 1 / 2 := by
    rw [← hφ1_sem, ← hφ2_sem]; exact hcontr.trans hinv
  have hAq : ‖φ‖ * q ^ (γ : ℝ) < 1 / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hq_pow (by positivity : 0 ≤ 2 * ‖φ‖); linarith
  have hq_gamma : q ^ (γ : ℝ) < 1 / 4 :=
    (le_mul_of_one_le_left (Real.rpow_nonneg hq0 _) (norm_boundary_ge_one hφ)).trans_lt hAq
  have h32_gamma : (3 / 2 : ℝ) ^ (γ : ℝ) < 3 / 2 := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt
      (by norm_num : (1 : ℝ) < 3 / 2) (by exact_mod_cast hγ_lt : (γ : ℝ) < 1)
  have h32q_gamma : ((3 / 2 : ℝ) * q) ^ (γ : ℝ) < 3 / 8 := by
    rw [Real.mul_rpow (by norm_num) hq0]
    have hmul := mul_le_mul_of_nonneg_right h32_gamma.le (Real.rpow_nonneg hq0 (γ : ℝ)); linarith
  have hq_lt : q < 1 / 4 := by
    rcases eq_or_lt_of_le hq0 with hqeq | hqpos
    · rw [← hqeq]; norm_num
    · have hq1 : q < 1 := by by_contra! h1q; linarith [Real.one_le_rpow h1q γ.coe_nonneg]
      have hle : q ≤ q ^ (γ : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hqpos hq1.le
          (by exact_mod_cast hγ_lt.le : (γ : ℝ) ≤ 1)
      exact hle.trans_lt hq_gamma
  refine ⟨hq_lt, fun m ↦ ?_⟩
  rw [show (3 / 2 : ℝ) * (q * ((3 / 2 : ℝ) * q) ^ m) = ((3 / 2 : ℝ) * q) ^ (m + 1) by
    rw [pow_succ', mul_assoc], rpow_nat_pow_comm (mul_nonneg (by norm_num) hq0) (γ : ℝ) (m + 1),
    show (((3 / 2 : ℝ) * q) ^ (γ : ℝ)) ^ (m + 1) =
      ((3 / 2 : ℝ) ^ (γ : ℝ) * q ^ (γ : ℝ)) * (((3 / 2 : ℝ) * q) ^ (γ : ℝ)) ^ m by
      rw [pow_succ', Real.mul_rpow (by norm_num) hq0]]
  have hlead : ‖φ‖ * ((3 / 2 : ℝ) ^ (γ : ℝ) * q ^ (γ : ℝ)) < 3 / 8 :=
    (by ring : ‖φ‖ * ((3 / 2 : ℝ) ^ (γ : ℝ) * q ^ (γ : ℝ)) =
      (3 / 2 : ℝ) ^ (γ : ℝ) * (‖φ‖ * q ^ (γ : ℝ))) ▸
      (mul_lt_mul' h32_gamma.le hAq (by positivity) (by norm_num)).trans_eq (by norm_num)
  have htail := pow_le_pow_left₀ (Real.rpow_nonneg (mul_nonneg (by norm_num) hq0) _) h32q_gamma.le m
  calc ‖φ‖ * ((3 / 2 : ℝ) ^ (γ : ℝ) * q ^ (γ : ℝ) * (((3 / 2 : ℝ) * q) ^ (γ : ℝ)) ^ m)
        = (‖φ‖ * ((3 / 2 : ℝ) ^ (γ : ℝ) * q ^ (γ : ℝ))) * (((3 / 2 : ℝ) * q) ^ (γ : ℝ)) ^ m := by
          ring
    _ ≤ (‖φ‖ * ((3 / 2 : ℝ) ^ (γ : ℝ) * q ^ (γ : ℝ))) * (3 / 8 : ℝ) ^ m := mul_le_mul_of_nonneg_left
      htail (mul_nonneg (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_nonneg hq0 _)))
    _ < (3 / 8 : ℝ) * (3 / 8 : ℝ) ^ m := mul_lt_mul_of_pos_right hlead (pow_pos (by norm_num) m)
    _ = (3 / 8 : ℝ) ^ (m + 1) := (pow_succ' (3 / 8 : ℝ) m).symm

private lemma exp_three_fifths_lt_two : Real.exp (3 / 5) < 2 := by
  have hpow : (Real.exp (3 / 5)) ^ 5 < (2 : ℝ) ^ 5 := by
    have h1 : (Real.exp (3 / 5)) ^ 5 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 := pow_lt_pow_left₀
      (Real.exp_one_lt_d9.trans (by norm_num)) (Real.exp_pos 1).le (by decide)
    rw [h1, h2]; linarith
  exact lt_of_pow_lt_pow_left₀ 5 (by positivity) hpow

private noncomputable def shellUpper (S : ℕ → ℝ) (M_bot : ℝ) (K m : ℕ) : ℝ :=
  if _h : m < K then max (S m) (shellUpper S M_bot K (m + 1)) else M_bot
termination_by K - m

private lemma shellUpper_of_ge (S : ℕ → ℝ) (M_bot : ℝ) {K m : ℕ} (hm : K ≤ m) :
    shellUpper S M_bot K m = M_bot := by rw [shellUpper]; simp only [not_lt.mpr hm, ↓reduceDIte]

private lemma shellUpper_of_lt (S : ℕ → ℝ) (M_bot : ℝ) {K m : ℕ} (hm : m < K) :
    shellUpper S M_bot K m = max (S m) (shellUpper S M_bot K (m + 1)) := by
  rw [shellUpper]; simp only [hm, ↓reduceDIte]

private lemma shellUpper_nonneg {S : ℕ → ℝ} {M_bot : ℝ} (hS : ∀ m, 0 ≤ S m) (hM : 0 ≤ M_bot)
    (K m : ℕ) : 0 ≤ shellUpper S M_bot K m := by
  by_cases hm : m < K
  · rw [shellUpper_of_lt S M_bot hm]; exact le_max_of_le_left (hS m)
  · rw [shellUpper_of_ge S M_bot (not_lt.mp hm)]; exact hM

private lemma shellUpper_antitone {S : ℕ → ℝ} {M_bot : ℝ} (K : ℕ) :
    ∀ {m n : ℕ}, m ≤ n → shellUpper S M_bot K n ≤ shellUpper S M_bot K m := by
  suffices h : ∀ d m n : ℕ, n - m = d → m ≤ n →
      shellUpper S M_bot K n ≤ shellUpper S M_bot K m from fun {m n} hmn ↦ h (n - m) m n rfl hmn
  intro d; induction d with
  | zero => intro m n _ hmn; rw [show m = n by omega]
  | succ d ih =>
    intro m n _ hmn; have hlt : m < n := by omega
    by_cases hmK : m < K
    · rw [shellUpper_of_lt S M_bot hmK]
      exact (ih (m + 1) n (by omega) hlt).trans (le_max_right _ _)
    · rw [shellUpper_of_ge S M_bot (not_lt.mp hmK),
        shellUpper_of_ge S M_bot ((not_lt.mp hmK).trans hmn)]

private lemma abs_vanishing_le_bot {γ : ℝ≥0} {N : ℕ}
    (e : vanishingSubspace γ 0 1 zero_le_one) (t : Set.Icc (0 : ℝ) 1)
    (ht : min (t : ℝ) (1 - t) ≤ 2 / (N : ℝ)) : |e.1 t| ≤ (2 / (N : ℝ)) ^ (γ : ℝ) * ‖e.1‖ := by
  have he_sem : e.1.seminorm = ‖e.1‖ := (norm_coe_eq_seminorm e).symm
  rcases le_total (t : ℝ) (1 - t) with htl | htr
  · have hd := e.1.holderWith.dist_le t ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, e.2.1, sub_zero, sub_zero, abs_of_nonneg t.2.1,
      ← HolderInterval.seminorm_def, he_sem] at hd
    exact (hd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow t.2.1
      (by simpa only [min_eq_left htl] using ht) γ.coe_nonneg) (norm_nonneg _))).trans_eq
      (mul_comm _ _)
  · have hd := e.1.holderWith.dist_le t ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, e.2.2, sub_zero, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr t.2.2), ← HolderInterval.seminorm_def, he_sem] at hd
    exact (hd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr t.2.2)
      (by simpa only [min_eq_right htr] using ht) γ.coe_nonneg) (norm_nonneg _))).trans_eq
      (mul_comm _ _)

private lemma abs_apply_le_shellUpper {γ : ℝ≥0} {N : ℕ}
    (e : vanishingSubspace γ 0 1 zero_le_one) (q : ℝ) (K : ℕ)
    (hK : q * ((3 / 2 : ℝ) * q) ^ K ≤ 2 / (N : ℝ)) (S : ℕ → ℝ)
    (hS : ∀ m < K, ∀ t : Set.Icc (0 : ℝ) 1,
      max (2 / (N : ℝ)) (q * ((3 / 2 : ℝ) * q) ^ (m + 1)) < min (t : ℝ) (1 - t) →
      min (t : ℝ) (1 - t) ≤ q * ((3 / 2 : ℝ) * q) ^ m → |e.1 t| ≤ S m)
    {k : ℕ} (hk : k ≤ K) (x : Set.Icc (0 : ℝ) 1)
    (hx : min (x : ℝ) (1 - x) ≤ q * ((3 / 2 : ℝ) * q) ^ k) :
    |e.1 x| ≤ shellUpper S ((2 / (N : ℝ)) ^ (γ : ℝ) * ‖e.1‖) K k := by
  let M_bot := (2 / (N : ℝ)) ^ (γ : ℝ) * ‖e.1‖
  by_cases hx_bot : min (x : ℝ) (1 - x) ≤ 2 / (N : ℝ)
  · exact (abs_vanishing_le_bot e x hx_bot).trans
      ((shellUpper_of_ge S M_bot le_rfl).symm.le.trans (shellUpper_antitone K hk))
  · push Not at hx_bot
    have hk_lt : k < K := by rcases lt_or_eq_of_le hk with hlt | rfl; exacts [hlt, by linarith]
    let J := (Finset.range K).filter fun j : ℕ ↦
      k ≤ j ∧ q * ((3 / 2 : ℝ) * q) ^ (j + 1) < min (x : ℝ) (1 - x)
    have hK1_mem : K - 1 ∈ J := by
      rw [Finset.mem_filter, Finset.mem_range]; refine ⟨by omega, by omega, ?_⟩
      rw [show K - 1 + 1 = K by omega]; exact hK.trans_lt hx_bot
    let j := J.min' ⟨K - 1, hK1_mem⟩
    have hj_mem := Finset.mem_filter.mp (J.min'_mem ⟨K - 1, hK1_mem⟩)
    have hj_range := Finset.mem_range.mp hj_mem.1; have hkj : k ≤ j := hj_mem.2.1
    have hj_le : min (x : ℝ) (1 - x) ≤ q * ((3 / 2 : ℝ) * q) ^ j := by
      rcases eq_or_lt_of_le hkj with heq | _
      · rw [← heq]; exact hx
      · have hj1_not : j - 1 ∉ J := fun hmem ↦ by
          have hle := J.min'_le (j - 1) hmem; change j ≤ j - 1 at hle; omega
        rw [Finset.mem_filter, Finset.mem_range] at hj1_not; push Not at hj1_not
        have hj1_le := hj1_not (by omega) (by omega); rwa [show j - 1 + 1 = j by omega] at hj1_le
    have hSj : S j ≤ shellUpper S M_bot K j := by
      rw [shellUpper_of_lt S M_bot hj_range]; exact le_max_left _ _
    exact ((hS j hj_range x (max_lt hx_bot hj_mem.2.2) hj_le).trans hSj).trans
      (shellUpper_antitone K hkj)

private lemma arg_dist_le_seminorm {φ₁ φ₂ : HolderInterval 1 0 1}
    (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1) (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0) (x : Set.Icc (0 : ℝ) 1) :
    (1 - φ₁ x ≤ φ₁.seminorm * (1 - (x : ℝ)) ∧ φ₂ x ≤ φ₂.seminorm * (x : ℝ)) ∧
      (1 - φ₁ x ≤ max φ₁.seminorm φ₂.seminorm ∧ φ₂ x ≤ max φ₁.seminorm φ₂.seminorm) := by
  have hd1 := φ₁.holderWith.dist_le ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ x
  rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, hφ₁_one, NNReal.coe_one, Real.rpow_one,
    ← HolderInterval.seminorm_def, abs_of_nonneg (sub_nonneg.mpr (hφ₁ x).2),
    abs_of_nonneg (sub_nonneg.mpr x.2.2)] at hd1
  have hd2 := φ₂.holderWith.dist_le x ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, hφ₂_zero, sub_zero, sub_zero, NNReal.coe_one,
    Real.rpow_one, ← HolderInterval.seminorm_def, abs_of_nonneg (hφ₂ x).1,
    abs_of_nonneg x.2.1] at hd2
  exact ⟨⟨hd1, hd2⟩,
    hd1.trans ((mul_le_mul_of_nonneg_left (sub_le_self 1 x.2.1) φ₁.seminorm_nonneg).trans
      (by rw [mul_one]; exact le_max_left _ _)),
    hd2.trans ((mul_le_mul_of_nonneg_left x.2.2 φ₂.seminorm_nonneg).trans
      (by rw [mul_one]; exact le_max_right _ _))⟩

private lemma nonlocalOp_abs_le_of_branch {a x₁ x₂ b u₁ u₂ : ℝ}
    (ha : |a| ≤ b) (h1a : |1 - a| ≤ 1 + b) (hx₁ : |x₁| ≤ u₁) (hx₂ : |x₂| ≤ u₂)
    (hb : 0 ≤ b) : |a * x₁ + (1 - a) * x₂| ≤ (1 + b) * u₂ + b * u₁ := by
  have h1 : |a * x₁ + (1 - a) * x₂| ≤ |a| * |x₁| + |1 - a| * |x₂| :=
    (abs_add_le _ _).trans_eq (by simp only [abs_mul])
  have h2 := mul_le_mul ha hx₁ (abs_nonneg _) hb
  have h3 := mul_le_mul h1a hx₂ (abs_nonneg _) (by linarith)
  linarith

section ShellNodeHelpers

variable {γ : ℝ≥0} {N : ℕ} {φ : HolderInterval γ 0 1} {φ₁ φ₂ : HolderInterval 1 0 1}
  (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1) (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1)
  (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
  (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
  (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
  (e : vanishingSubspace γ 0 1 zero_le_one) (K : ℕ)
  (hK : max φ₁.seminorm φ₂.seminorm *
    ((3 / 2 : ℝ) * max φ₁.seminorm φ₂.seminorm) ^ K ≤ 2 / (N : ℝ))
  (S : ℕ → ℝ)
  (hS : ∀ m < K, ∀ t : Set.Icc (0 : ℝ) 1,
    max (2 / (N : ℝ)) (max φ₁.seminorm φ₂.seminorm *
      ((3 / 2 : ℝ) * max φ₁.seminorm φ₂.seminorm) ^ (m + 1)) < min (t : ℝ) (1 - t) →
    min (t : ℝ) (1 - t) ≤ max φ₁.seminorm φ₂.seminorm *
      ((3 / 2 : ℝ) * max φ₁.seminorm φ₂.seminorm) ^ m → |e.1 t| ≤ S m)

include hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero e K hK S hS

private lemma shell_node_nonlocalOp_le {m : ℕ} (hm : m < K) {t : Set.Icc (0 : ℝ) 1}
    (ht_gt : 2 / (N : ℝ) < min (t : ℝ) (1 - t))
    (ht_le : min (t : ℝ) (1 - t) ≤ max φ₁.seminorm φ₂.seminorm *
      ((3 / 2 : ℝ) * max φ₁.seminorm φ₂.seminorm) ^ m)
    (s : Set.Icc (0 : ℝ) 1) (hst : |(s : ℝ) - t| ≤ 1 / (N : ℝ)) :
    let q := max φ₁.seminorm φ₂.seminorm
    let b := ‖φ‖ * ((3 / 2 : ℝ) * (q * ((3 / 2 : ℝ) * q) ^ m)) ^ (γ : ℝ)
    let U := shellUpper S ((2 / (N : ℝ)) ^ (γ : ℝ) * ‖e.1‖) K
    |nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ e.1 s| ≤ (1 + b) * U (m + 1) + b * U 0 := by
  intro q b U
  have hφ_sem : φ.seminorm = ‖φ‖ := (norm_eq_seminorm_of_mem_boundarySet hφ).symm
  have h2N : 2 / (N : ℝ) = 2 * (1 / (N : ℝ)) := by ring
  obtain ⟨⟨h1s, h2s⟩, h1q, h2q⟩ := arg_dist_le_seminorm hφ₁ hφ₂ hφ₁_one hφ₂_zero s
  have he_U0_1 := abs_apply_le_shellUpper e q K hK S hS (Nat.zero_le K) ⟨φ₁ s, hφ₁ s⟩
    (by simpa only [pow_zero, mul_one] using (min_le_right _ _).trans h1q)
  have he_U0_2 := abs_apply_le_shellUpper e q K hK S hS (Nat.zero_le K) ⟨φ₂ s, hφ₂ s⟩
    (by simpa only [pow_zero, mul_one] using (min_le_left _ _).trans h2q)
  have hb_nn : 0 ≤ b := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (mul_nonneg (by norm_num)
    (mul_nonneg (le_max_of_le_left φ₁.seminorm_nonneg) (pow_nonneg (mul_nonneg (by norm_num)
      (le_max_of_le_left φ₁.seminorm_nonneg)) m))) _)
  rw [nonlocalOp_apply]; rcases le_total (t : ℝ) (1 - t) with htl | htr
  · rw [min_eq_left htl, h2N] at ht_gt; rw [min_eq_left htl] at ht_le
    change (t : ℝ) ≤ q * ((3 / 2 : ℝ) * q) ^ m at ht_le
    have hs_le : (s : ℝ) ≤ (3 / 2 : ℝ) * (q * ((3 / 2 : ℝ) * q) ^ m) := by
      linarith [(abs_le.mp hst).2]
    have hφs : |φ s| ≤ b := by
      have hd := φ.holderWith.dist_le s ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
      rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, hφ.1, sub_zero, sub_zero,
        abs_of_nonneg s.2.1, ← HolderInterval.seminorm_def, hφ_sem] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow s.2.1 hs_le γ.coe_nonneg)
        (norm_nonneg _))
    have h1φs : |1 - φ s| ≤ 1 + b := by
      have hsub := abs_sub (1 : ℝ) (φ s); rw [abs_one] at hsub; linarith
    have he_Um1 := abs_apply_le_shellUpper e q K hK S hS hm ⟨φ₂ s, hφ₂ s⟩ ((min_le_left _ _).trans
      (h2s.trans ((mul_le_mul (le_max_right _ _) hs_le s.2.1
        (le_max_of_le_right φ₂.seminorm_nonneg)).trans_eq (by rw [pow_succ']; ring))))
    exact nonlocalOp_abs_le_of_branch hφs h1φs he_U0_1 he_Um1 hb_nn
  · rw [min_eq_right htr, h2N] at ht_gt; rw [min_eq_right htr] at ht_le
    change 1 - (t : ℝ) ≤ q * ((3 / 2 : ℝ) * q) ^ m at ht_le
    have h1ms_le : 1 - (s : ℝ) ≤ (3 / 2 : ℝ) * (q * ((3 / 2 : ℝ) * q) ^ m) := by
      linarith [(abs_le.mp hst).1]
    have h1φs : |1 - φ s| ≤ b := by
      have hd := φ.holderWith.dist_le ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ s
      rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, hφ.2, abs_of_nonneg (sub_nonneg.mpr s.2.2),
        ← HolderInterval.seminorm_def, hφ_sem] at hd
      exact hd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr s.2.2)
        h1ms_le γ.coe_nonneg) (norm_nonneg _))
    have hφs : |φ s| ≤ 1 + b := by
      rw [show |φ s| = |1 - (1 - φ s)| by ring_nf]
      have htri := abs_sub (1 : ℝ) (1 - φ s); rw [abs_one] at htri; linarith
    have he_Um1 := abs_apply_le_shellUpper e q K hK S hS hm ⟨φ₁ s, hφ₁ s⟩ ((min_le_right _ _).trans
      (h1s.trans ((mul_le_mul (le_max_left _ _) h1ms_le (sub_nonneg.mpr s.2.2)
        (le_max_of_le_left φ₁.seminorm_nonneg)).trans_eq (by rw [pow_succ']; ring))))
    have hres := nonlocalOp_abs_le_of_branch (a := 1 - φ s) h1φs
      (by simpa only [sub_sub_cancel] using hφs) he_U0_2 he_Um1 hb_nn
    simpa only [sub_sub_cancel, add_comm] using hres

private lemma nonlocalOp_supNorm_le_of_shell (hS_nn : ∀ m, 0 ≤ S m) :
    (nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ e.1).supNorm ≤
      2 * ‖φ‖ * shellUpper S ((2 / (N : ℝ)) ^ (γ : ℝ) * ‖e.1‖) K 0 := by
  let q := max φ₁.seminorm φ₂.seminorm
  let U0 := shellUpper S ((2 / (N : ℝ)) ^ (γ : ℝ) * ‖e.1‖) K 0
  have hU0_nn : 0 ≤ U0 := shellUpper_nonneg hS_nn (by positivity) K 0
  refine (nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ e.1).supNorm_le (by positivity) fun s ↦ ?_
  obtain ⟨_, h1q, h2q⟩ := arg_dist_le_seminorm hφ₁ hφ₂ hφ₁_one hφ₂_zero s
  have he1 := abs_apply_le_shellUpper e q K hK S hS (Nat.zero_le K) ⟨φ₁ s, hφ₁ s⟩
    (by simpa only [pow_zero, mul_one] using (min_le_right _ _).trans h1q)
  have he2 := abs_apply_le_shellUpper e q K hK S hS (Nat.zero_le K) ⟨φ₂ s, hφ₂ s⟩
    (by simpa only [pow_zero, mul_one] using (min_le_left _ _).trans h2q)
  have h1φs : |1 - φ s| ≤ ‖φ‖ := by
    have hd := φ.holderWith.dist_le ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ s
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, hφ.2,
      abs_of_nonneg (sub_nonneg.mpr s.2.2), ← HolderInterval.seminorm_def,
      ← norm_eq_seminorm_of_mem_boundarySet hφ] at hd
    exact hd.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_one (sub_nonneg.mpr s.2.2) (by linarith [s.2.1]) γ.coe_nonneg)
      (norm_nonneg _)).trans_eq (mul_one _))
  rw [nonlocalOp_apply]
  have htri : |φ s * e.1 ⟨φ₁ s, hφ₁ s⟩ + (1 - φ s) * e.1 ⟨φ₂ s, hφ₂ s⟩| ≤
      |φ s| * |e.1 ⟨φ₁ s, hφ₁ s⟩| + |1 - φ s| * |e.1 ⟨φ₂ s, hφ₂ s⟩| :=
    (abs_add_le _ _).trans_eq (by simp only [abs_mul])
  have hm1 := mul_le_mul (φ.abs_apply_le_norm s) he1 (abs_nonneg _) (norm_nonneg _)
  have hm2 := mul_le_mul h1φs he2 (abs_nonneg _) (norm_nonneg _)
  linarith

end ShellNodeHelpers

private lemma abs_projOp_le_of_nodes {γ : ℝ≥0} (hγ1 : γ ≤ 1) (N : ℕ) (hN : 0 < N)
    (u : HolderInterval γ 0 1) (i : Fin N) (t : Set.Icc (0 : ℝ) 1)
    (hti : (t : ℝ) ∈ Set.Icc
      ((IntervalSubdivision.uniform zero_lt_one.le N hN).pts i.castSucc)
      ((IntervalSubdivision.uniform zero_lt_one.le N hN).pts i.succ)) {B : ℝ}
    (h0 : |u ⟨(IntervalSubdivision.uniform zero_lt_one.le N hN).pts i.castSucc,
      (IntervalSubdivision.uniform zero_lt_one.le N hN).pts_mem_Icc i.castSucc⟩| ≤ B)
    (h1 : |u ⟨(IntervalSubdivision.uniform zero_lt_one.le N hN).pts i.succ,
      (IntervalSubdivision.uniform zero_lt_one.le N hN).pts_mem_Icc i.succ⟩| ≤ B) :
    |projOp zero_lt_one N hN hγ1 u t| ≤ B :=
  abs_le.mpr ⟨(le_min (abs_le.mp h0).1 (abs_le.mp h1).1).trans (projOp_apply_ge_min_nodes
      zero_lt_one N hN hγ1 u i t hti),
    (projOp_apply_le_max_nodes zero_lt_one N hN hγ1 u i t hti).trans (max_le (abs_le.mp h0).2
      (abs_le.mp h1).2)⟩

private lemma shell_unroll {K : ℕ} {U b E_shell : ℕ → ℝ} (hb0 : ∀ m < K, 0 ≤ b m)
    (hstep : ∀ m < K, U m ≤ E_shell m + (1 + b m) * U (m + 1) + b m * U 0) :
    ∀ k ≤ K, let P : ℕ → ℝ := fun j ↦ ∏ i ∈ Finset.range j, (1 + b i)
      U 0 ≤ (∑ m ∈ Finset.range k, P m * E_shell m) + P k * U k + (P k - 1) * U 0 := by
  intro k hk P; induction k with
  | zero => simp [P]
  | succ k ih =>
    have hkK : k < K := hk; have ihk := ih hkK.le
    have hPk0 : 0 ≤ P k :=
      Finset.prod_nonneg fun i hi ↦ by linarith [hb0 i ((Finset.mem_range.mp hi).trans hkK)]
    have hmul := mul_le_mul_of_nonneg_left (hstep k hkK) hPk0
    have hPsucc : P (k + 1) = P k * (1 + b k) := Finset.prod_range_succ (fun i ↦ 1 + b i) k
    have hPb : P k * b k = P (k + 1) - P k := by rw [hPsucc]; ring
    have hmul' : P k * U k ≤ P k * E_shell k + P (k + 1) * U (k + 1) + (P (k + 1) - P k) * U 0 :=
      by rw [← hPb, hPsucc]; linarith
    rw [Finset.sum_range_succ]; linarith

private lemma prod_one_add_shell_le_exp {b : ℕ → ℝ} (hb0 : ∀ m, 0 ≤ b m)
    (hb_lt : ∀ m, b m < (3 / 8 : ℝ) ^ (m + 1)) (j : ℕ) :
    ∏ i ∈ Finset.range j, (1 + b i) ≤ Real.exp (3 / 5) := by
  have hmul : ∑ i ∈ Finset.range j, (3 / 8 : ℝ) ^ (i + 1) =
      (3 / 8 : ℝ) * ∑ i ∈ Finset.range j, (3 / 8 : ℝ) ^ i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ pow_succ' _ _
  have hgeom : ∑ i ∈ Finset.range j, (3 / 8 : ℝ) ^ (i + 1) ≤ 3 / 5 := by
    rw [hmul, geom_sum_eq (by norm_num : (3 / 8 : ℝ) ≠ 1),
      show (3 / 8 : ℝ) * (((3 / 8 : ℝ) ^ j - 1) / (3 / 8 - 1)) =
        (3 / 5 : ℝ) * (1 - (3 / 8 : ℝ) ^ j) by ring]
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8) j]
  exact (Real.prod_one_add_le_exp_sum (Finset.range j) hb0).trans (Real.exp_le_exp.mpr
    ((Finset.sum_le_sum fun i _ ↦ (hb_lt i).le).trans hgeom))

private lemma ceil_log_ratio_spec {q : ℝ} (hq0 : 0 ≤ q) (hq14 : q < 1 / 4)
    {N : ℕ} (hN : 0 < N) :
    let K := Nat.ceil (Real.log (N : ℝ) / Real.log (8 / 3))
    q * ((3 / 2 : ℝ) * q) ^ K ≤ 2 / (N : ℝ) ∧
      (K : ℝ) ≤ (Real.log (8 / 3))⁻¹ * (1 + Real.log (N : ℝ)) := by
  intro K; have hlog83_pos : 0 < Real.log (8 / 3) := Real.log_pos (by norm_num)
  have hlog83_lt1 : Real.log (8 / 3) < 1 := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (by norm_num) (by linarith [Real.exp_one_gt_d9])
  have hK_le : (K : ℝ) ≤ (Real.log (8 / 3))⁻¹ * (1 + Real.log (N : ℝ)) := by
    have hceil := (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hN))
      hlog83_pos.le)).le
    have h1 : (1 : ℝ) ≤ (Real.log (8 / 3))⁻¹ := (one_le_inv₀ hlog83_pos).mpr hlog83_lt1.le
    calc (K : ℝ) ≤ Real.log (N : ℝ) / Real.log (8 / 3) + 1 := hceil
      _ = (Real.log (8 / 3))⁻¹ * Real.log (N : ℝ) + 1 := by ring
      _ ≤ (Real.log (8 / 3))⁻¹ * Real.log (N : ℝ) + (Real.log (8 / 3))⁻¹ := by linarith
      _ = (Real.log (8 / 3))⁻¹ * (1 + Real.log (N : ℝ)) := by ring
  have h38_pow : (3 / 8 : ℝ) ^ K ≤ 1 / (N : ℝ) := by
    have hlog_le := (div_le_iff₀ hlog83_pos).mp (Nat.le_ceil (Real.log (N : ℝ) / Real.log (8 / 3)))
    have hexp_le : (N : ℝ) ≤ (8 / 3 : ℝ) ^ K := by
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [← Real.exp_log hNpos, ← Real.exp_log (by positivity : (0 : ℝ) < (8 / 3 : ℝ) ^ K),
        Real.log_pow]; exact Real.exp_le_exp.mpr hlog_le
    rw [show (3 / 8 : ℝ) = (8 / 3 : ℝ)⁻¹ by norm_num, inv_pow, one_div]
    exact inv_anti₀ (by positivity) hexp_le
  have hmain : q * ((3 / 2 : ℝ) * q) ^ K ≤ 2 / (N : ℝ) :=
    (mul_le_mul (by linarith : q ≤ 1) (pow_le_pow_left₀ (by positivity)
      (by linarith : (3 / 2 : ℝ) * q ≤ 3 / 8) K) (by positivity) zero_le_one).trans
      ((one_mul _).le.trans (h38_pow.trans (by gcongr; norm_num)))
  exact ⟨hmain, hK_le⟩

private lemma collocation_contraction_prod_lt_one {γ : ℝ≥0} {φ : HolderInterval γ 0 1}
    {φ₁ φ₂ : HolderInterval 1 0 1}
    (hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) <
      (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))⁻¹) :
    (1 + (2 : ℝ) ^ (1 - (γ : ℝ))) * (2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ))) < 1 := by
  have hpos : (0 : ℝ) < 1 + (2 : ℝ) ^ (1 - (γ : ℝ)) := by positivity
  simpa only [mul_inv_cancel₀ hpos.ne'] using mul_lt_mul_of_pos_left hcontr hpos

private lemma shell_envelope_constants_pos {γ : ℝ≥0} {φ : HolderInterval γ 0 1}
    {φ₁ φ₂ : HolderInterval 1 0 1} (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) <
      (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))⁻¹) :
    0 < 1 + 4 * ‖φ‖ * (2 - Real.exp (3 / 5))⁻¹ * (Real.log (8 / 3))⁻¹ ∧
      0 < 4 * ‖φ‖ * (2 - Real.exp (3 / 5))⁻¹ * (2 : ℝ) ^ (γ : ℝ) ∧
      0 < (1 - (1 + (2 : ℝ) ^ (1 - (γ : ℝ))) * (2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
        (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ))))⁻¹ := by
  have hexp_pos : 0 < 2 - Real.exp (3 / 5) := sub_pos.mpr exp_three_fifths_lt_two
  have hlog_pos : 0 < Real.log (8 / 3) := Real.log_pos (by norm_num)
  have hφ_pos : 0 < ‖φ‖ := zero_lt_one.trans_le (norm_boundary_ge_one hφ)
  exact ⟨by positivity, by positivity,
    inv_pos.mpr (sub_pos.mpr (collocation_contraction_prod_lt_one hcontr))⟩

private lemma one_add_log_mul_rpow_sub_le {N : ℕ} (hN : 0 < N) {δ β : ℝ} (hδ : 0 < δ) :
    (1 + Real.log (N : ℝ)) * (1 / (N : ℝ)) ^ β ≤ (1 + δ⁻¹) * (1 / (N : ℝ)) ^ (β - δ) := by
  have hx_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1N_pos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have hlog_mul : (1 + Real.log (N : ℝ)) * (1 / (N : ℝ)) ^ δ ≤ 1 + δ⁻¹ := by
    have hinv_le1 : (1 / (N : ℝ)) ^ δ ≤ 1 := by
      rw [one_div, Real.inv_rpow hx_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (Nat.one_le_cast.mpr hN) hδ.le)
    have hlog_pow : Real.log (N : ℝ) ≤ δ⁻¹ * (N : ℝ) ^ δ := by
      have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos δ)
      rw [Real.log_rpow hx_pos] at hlog; rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ hδ]; linarith
    have hlog_m : Real.log (N : ℝ) * (1 / (N : ℝ)) ^ δ ≤ δ⁻¹ := by
      rw [one_div, Real.inv_rpow hx_pos.le]
      calc Real.log (N : ℝ) * ((N : ℝ) ^ δ)⁻¹ ≤ (δ⁻¹ * (N : ℝ) ^ δ) * ((N : ℝ) ^ δ)⁻¹ :=
            mul_le_mul_of_nonneg_right hlog_pow (by positivity)
        _ = δ⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hx_pos δ).ne', mul_one]
    linarith
  rw [show (1 / (N : ℝ)) ^ β = (1 / (N : ℝ)) ^ δ * (1 / (N : ℝ)) ^ (β - δ) by
    rw [← Real.rpow_add h1N_pos, add_sub_cancel], ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hlog_mul (by positivity)

private lemma supNorm_projOp_toHolderInterval_sub_le_k1 {γ β : ℝ≥0} (hβ0 : 0 < β) (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (N : ℕ) (hN : 0 < N) (u : C1HolderInterval β (zero_lt_one' ℝ)) :
    (projOp zero_lt_one N hN hγ1 (u.toHolderInterval hγ0 hγ1) -
        u.toHolderInterval hγ0 hγ1).supNorm ≤
      (2 : ℝ) ^ (-2 : ℝ) * (1 / (N : ℝ)) ^ (1 + (β : ℝ)) * ‖u‖ := by
  let P := IntervalSubdivision.uniform (zero_le_one' ℝ) N hN
  let uExt : ℝ → ℝ := fun x ↦ u.toFun (Set.projIcc 0 1 zero_le_one x)
  let u'Ext : ℝ → ℝ := fun x ↦ u.derivFun (Set.projIcc 0 1 zero_le_one x)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt uExt (u'Ext t) (Set.Icc 0 1) t := fun t ht ↦ by
    simpa only [u'Ext, Set.projIcc_of_mem zero_le_one ht] using u.hasDerivWithinAt t ht
  have hu'Ext : HolderOnWith (nnHolderNorm β (u.derivFun : Set.Icc (0 : ℝ) 1 → ℝ)) β u'Ext
      (Set.Icc 0 1) := HolderOnWith.of_dist_le fun s hs t ht ↦ by
    dsimp only [u'Ext]; rw [Set.projIcc_of_mem zero_le_one hs, Set.projIcc_of_mem zero_le_one ht]
    exact u.derivFun.holderWith.dist_le ⟨s, hs⟩ ⟨t, ht⟩
  refine (projOp zero_lt_one N hN hγ1 (u.toHolderInterval hγ0 hγ1) -
      u.toHolderInterval hγ0 hγ1).supNorm_le (by positivity) fun t ↦ ?_
  have hcongr : P.piecewiseLinear (fun x ↦ (u.toHolderInterval hγ0 hγ1)
      (Set.projIcc 0 1 zero_le_one x)) = P.piecewiseLinear uExt := by
    funext x; simp only [IntervalSubdivision.piecewiseLinear_def]
    split_ifs <;> simp [uExt, C1HolderInterval.toHolderInterval_apply, C1HolderInterval.toFun_apply]
  have hpt : |(projOp zero_lt_one N hN hγ1 (u.toHolderInterval hγ0 hγ1) -
      u.toHolderInterval hγ0 hγ1) t| = ‖P.piecewiseLinear uExt t - uExt t‖ := by
    rw [HolderInterval.sub_apply, projOp_apply, hcongr, Real.norm_eq_abs,
      C1HolderInterval.toHolderInterval_apply, ← C1HolderInterval.toFun_apply]
    dsimp only [uExt]; rw [Set.projIcc_of_mem zero_le_one t.2]
  have hbd := IntervalSubdivision.norm_piecewiseLinear_sub_le_of_hasDerivWithinAt_holderOnWith
    zero_lt_one P hβ0 hderiv hu'Ext t.2
  have hmesh : P.mesh = 1 / (N : ℝ) := by
    dsimp only [P]; rw [IntervalSubdivision.mesh_uniform, sub_zero]
  have hsem : (nnHolderNorm β (u.derivFun : Set.Icc (0 : ℝ) 1 → ℝ) : ℝ) ≤ ‖u‖ := by
    rw [← u.derivFun.seminorm_def]
    exact (u.derivFun.seminorm_le_norm zero_le_one).trans u.norm_derivFun_le
  rw [hpt]; calc ‖P.piecewiseLinear uExt t - uExt t‖ ≤ (2 : ℝ) ^ (-2 : ℝ) *
      (nnHolderNorm β (u.derivFun : Set.Icc (0 : ℝ) 1 → ℝ) : ℝ) * P.mesh ^ (1 + (β : ℝ)) := hbd
    _ ≤ (2 : ℝ) ^ (-2 : ℝ) * ‖u‖ * (1 / (N : ℝ)) ^ (1 + (β : ℝ)) := by rw [hmesh]; gcongr
    _ = (2 : ℝ) ^ (-2 : ℝ) * (1 / (N : ℝ)) ^ (1 + (β : ℝ)) * ‖u‖ := by ring

private lemma rpow_one_add_eq {x y : ℝ} (hx : 0 < x) : x * x ^ y = x ^ (1 + y) := by
  conv_lhs => lhs; rw [← Real.rpow_one x]
  exact (Real.rpow_add hx 1 y).symm

private lemma supNorm_kill_log_rpow {N : ℕ} (hN : 0 < N) {C0 c δ β M : ℝ} (hC0 : 0 ≤ C0)
    (hc : 0 ≤ c) (hδ : 0 < δ) (hM : 0 ≤ M) :
    C0 * (1 + Real.log (N : ℝ)) * (c * (1 / (N : ℝ)) ^ β * M) ≤
      C0 * c * (1 + δ⁻¹) * (1 / (N : ℝ)) ^ (β - δ) * M := by
  have hkill := one_add_log_mul_rpow_sub_le hN hδ (β := β)
  calc C0 * (1 + Real.log (N : ℝ)) * (c * (1 / (N : ℝ)) ^ β * M)
        = C0 * c * ((1 + Real.log (N : ℝ)) * (1 / (N : ℝ)) ^ β) * M := by ring
    _ ≤ C0 * c * ((1 + δ⁻¹) * (1 / (N : ℝ)) ^ (β - δ)) * M := by gcongr
    _ = _ := by ring

private lemma supNorm_log_self_mul {C0 C1 CH c L A B M : ℝ}
    (hL : 0 ≤ L) (hC1 : 0 ≤ C1) (hCH : 0 ≤ CH) (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M) :
    C0 * (1 + L) * (c * (A * B) * M) + C1 * (CH * A * M) * B ≤
      (C0 * c + C1 * CH) * (1 + L) * (A * B) * M := by
  have h1 : C1 * (CH * A * M) * B ≤ C1 * CH * (1 + L) * (A * B) * M := by
    calc C1 * (CH * A * M) * B = C1 * CH * 1 * (A * B) * M := by ring
      _ ≤ C1 * CH * (1 + L) * (A * B) * M := by gcongr; linarith
  linarith

private noncomputable def shellC0 {γ : ℝ≥0} (φ : HolderInterval γ 0 1) : ℝ :=
  1 + 4 * ‖φ‖ * (2 - Real.exp (3 / 5))⁻¹ * (Real.log (8 / 3))⁻¹

private noncomputable def shellC1 {γ : ℝ≥0} (φ : HolderInterval γ 0 1) : ℝ :=
  4 * ‖φ‖ * (2 - Real.exp (3 / 5))⁻¹ * (2 : ℝ) ^ (γ : ℝ)

private noncomputable def shellCH {γ : ℝ≥0} (φ : HolderInterval γ 0 1)
    (φ₁ φ₂ : HolderInterval 1 0 1) (p : ℝ) : ℝ :=
  (1 - (1 + (2 : ℝ) ^ (1 - (γ : ℝ))) * (2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
    (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ))))⁻¹ * (2 : ℝ) ^ (p - (γ : ℝ))

private lemma shellCH_pos {γ : ℝ≥0} {φ : HolderInterval γ 0 1} {φ₁ φ₂ : HolderInterval 1 0 1}
    (hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) <
      (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))⁻¹) (p : ℝ) : 0 < shellCH φ φ₁ φ₂ p :=
  mul_pos (inv_pos.mpr (sub_pos.mpr (collocation_contraction_prod_lt_one hcontr))) (by positivity)

private lemma supNorm_projOp_ofExponentLe_sub_le {γ β : ℝ≥0} (hγ0 : 0 < γ) (hγβ : γ ≤ β)
    (hβ1 : β ≤ 1) (N : ℕ) (hN : 0 < N) (f : HolderInterval γ 0 1) (f_β : HolderInterval β 0 1)
    (hf : HolderInterval.ofExponentLe hγβ f_β = f) :
    (f - projOp zero_lt_one N hN (hγβ.trans hβ1) f).supNorm ≤
      (2 : ℝ) ^ (-(β : ℝ)) * (1 / (N : ℝ)) ^ (β : ℝ) * ‖f_β‖ := by
  have hr_neg : (f - projOp zero_lt_one N hN (hγβ.trans hβ1) f).supNorm =
      (projOp zero_lt_one N hN hβ1 f_β - f_β).supNorm := by
    rw [HolderInterval.supNorm_def, HolderInterval.supNorm_def]; refine iSup_congr fun t ↦ ?_
    rw [HolderInterval.sub_apply, HolderInterval.sub_apply, projOp_apply, projOp_apply, ← hf]
    have hcongr : (IntervalSubdivision.uniform zero_le_one N hN).piecewiseLinear
        (fun x ↦ (HolderInterval.ofExponentLe hγβ f_β) (Set.projIcc 0 1 zero_le_one x)) =
        (IntervalSubdivision.uniform zero_le_one N hN).piecewiseLinear
          (fun x ↦ f_β (Set.projIcc 0 1 zero_le_one x)) := by
      funext x; simp only [IntervalSubdivision.piecewiseLinear_def]
      split_ifs <;> simp [HolderInterval.ofExponentLe_apply]
    rw [hcongr, HolderInterval.ofExponentLe_apply, abs_sub_comm]
  rw [hr_neg]; exact supNorm_projOp_sub_le_k0 (hγ0.trans_le hγβ) hβ1 N hN f_β

section UniformEnvelope

variable {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ_lt : γ < 1)
  {φ : HolderInterval γ 0 1} {φ₁ φ₂ : HolderInterval 1 0 1}
  (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1) (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1)
  (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
  (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
  (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
  (hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
    (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) <
    (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))⁻¹)

include hγ0 hγ_lt hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr

/-- General dyadic/geometric shell envelope supremum bound for solutions of
`e = r + P_h (T e)` in `vanishingSubspace γ 0 1 zero_le_one` when `0 < γ < 1` and the collocation
contraction hypothesis holds. -/
theorem supNorm_le_of_shell_bound (N : ℕ) (hN : 0 < N)
    (e : vanishingSubspace γ 0 1 zero_le_one) (r : HolderInterval γ 0 1)
    (he : (e : HolderInterval γ 0 1) =
      r + projOp zero_lt_one N hN hγ_lt.le (nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ e.1))
    (K : ℕ) (hK : max φ₁.seminorm φ₂.seminorm *
      ((3 / 2 : ℝ) * max φ₁.seminorm φ₂.seminorm) ^ K ≤ 2 / (N : ℝ))
    (E_top : ℝ) (hE_top0 : 0 ≤ E_top) (hE_top : ∀ t : Set.Icc (0 : ℝ) 1,
      max φ₁.seminorm φ₂.seminorm < min (t : ℝ) (1 - t) → |r t| ≤ E_top)
    (E_shell : ℕ → ℝ) (hE_shell : ∀ m < K, 0 ≤ E_shell m ∧ ∀ t : Set.Icc (0 : ℝ) 1,
      max (2 / (N : ℝ)) (max φ₁.seminorm φ₂.seminorm *
        ((3 / 2 : ℝ) * max φ₁.seminorm φ₂.seminorm) ^ (m + 1)) < min (t : ℝ) (1 - t) →
      min (t : ℝ) (1 - t) ≤ max φ₁.seminorm φ₂.seminorm *
        ((3 / 2 : ℝ) * max φ₁.seminorm φ₂.seminorm) ^ m → |r t| ≤ E_shell m) :
    e.1.supNorm ≤ E_top + 2 * ‖φ‖ * (2 - Real.exp (3 / 5))⁻¹ *
      (2 * (2 / (N : ℝ)) ^ (γ : ℝ) * ‖e.1‖ + 2 * ∑ m ∈ Finset.range K, E_shell m) := by
  have _hγ0 : 0 < γ := hγ0
  let q := max φ₁.seminorm φ₂.seminorm
  let r_seq : ℕ → ℝ := fun m ↦ q * ((3 / 2 : ℝ) * q) ^ m
  let M_bot : ℝ := (2 / (N : ℝ)) ^ (γ : ℝ) * ‖e.1‖
  let S : ℕ → ℝ := fun m ↦ ⨆ t : Set.Icc (0 : ℝ) 1,
    if max (2 / (N : ℝ)) (r_seq (m + 1)) < min (t : ℝ) (1 - t) ∧
        min (t : ℝ) (1 - t) ≤ r_seq m then |e.1 t| else 0
  let U := shellUpper S M_bot K
  let b : ℕ → ℝ := fun m ↦ ‖φ‖ * ((3 / 2 : ℝ) * r_seq m) ^ (γ : ℝ)
  have hM0 : 0 ≤ M_bot := mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _)
  have hS_nn : ∀ m, 0 ≤ S m := fun m ↦ Real.iSup_nonneg fun t ↦ by split_ifs <;> positivity
  have hS_bdd : ∀ m, BddAbove (Set.range fun t : Set.Icc (0 : ℝ) 1 ↦
      if max (2 / (N : ℝ)) (r_seq (m + 1)) < min (t : ℝ) (1 - t) ∧
          min (t : ℝ) (1 - t) ≤ r_seq m then |e.1 t| else 0) := fun m ↦ ⟨e.1.supNorm, by
    rintro _ ⟨t, rfl⟩; dsimp only; split_ifs
    · exact e.1.abs_apply_le_supNorm t
    · exact e.1.supNorm_nonneg⟩
  have hS_le : ∀ m < K, ∀ t : Set.Icc (0 : ℝ) 1,
      max (2 / (N : ℝ)) (r_seq (m + 1)) < min (t : ℝ) (1 - t) →
      min (t : ℝ) (1 - t) ≤ r_seq m → |e.1 t| ≤ S m := fun m _ t h1 h2 ↦ by
    simpa only [S, h1, h2, and_self, ↓reduceIte] using le_ciSup (hS_bdd m) t
  have hU_nn : ∀ m, 0 ≤ U m := shellUpper_nonneg hS_nn hM0 K
  have hb_lt := (shell_contraction_bounds hγ_lt hφ₁ hφ hφ₂_zero hcontr).2
  have hb0 : ∀ m, 0 ≤ b m := fun m ↦ mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (mul_nonneg
    (by norm_num) (mul_nonneg (le_max_of_le_left φ₁.seminorm_nonneg)
      (pow_nonneg (mul_nonneg (by norm_num) (le_max_of_le_left φ₁.seminorm_nonneg)) m))) _)
  have hstep : ∀ m < K, U m ≤ E_shell m + (1 + b m) * U (m + 1) + b m * U 0 := by
    intro m hm; set RHS := E_shell m + (1 + b m) * U (m + 1) + b m * U 0
    have hRHS0 : 0 ≤ RHS := add_nonneg (add_nonneg (hE_shell m hm).1
      (mul_nonneg (by linarith [hb0 m]) (hU_nn (m + 1)))) (mul_nonneg (hb0 m) (hU_nn 0))
    have hSm : S m ≤ RHS := by
      dsimp only [S]; refine Real.iSup_le (fun t ↦ ?_) hRHS0; split_ifs with hshell
      · let P := IntervalSubdivision.uniform zero_lt_one.le N hN
        obtain ⟨i, hti⟩ := P.exists_mem_Icc t.2
        have hlen : P.pts i.succ - P.pts i.castSucc = 1 / (N : ℝ) := by
          have hl := IntervalSubdivision.uniform_cell_length zero_lt_one.le N hN i
          rw [sub_zero] at hl; exact hl
        have ht_gt : 2 / (N : ℝ) < min (t : ℝ) (1 - t) := lt_of_le_of_lt (le_max_left _ _) hshell.1
        have hnode0 := shell_node_nonlocalOp_le hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero e K hK S hS_le hm
          ht_gt hshell.2 ⟨P.pts i.castSucc, P.pts_mem_Icc i.castSucc⟩ (by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hti.1)]; linarith [hti.2, hlen])
        have hnode1 := shell_node_nonlocalOp_le hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero e K hK S hS_le hm
          ht_gt hshell.2 ⟨P.pts i.succ, P.pts_mem_Icc i.succ⟩ (by
            rw [abs_of_nonneg (sub_nonneg.mpr hti.2)]; linarith [hti.1, hlen])
        have hPbd := abs_projOp_le_of_nodes hγ_lt.le N hN (nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ e.1)
          i t hti hnode0 hnode1
        have he_t := DFunLike.congr_fun he t; rw [HolderInterval.add_apply] at he_t
        have htri : |e.1 t| ≤ |r t| + |projOp zero_lt_one N hN hγ_lt.le
            (nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ e.1) t| := by rw [he_t]; exact abs_add_le _ _
        have hr_bd := (hE_shell m hm).2 t hshell.1 hshell.2; dsimp only [RHS, b, U]; linarith
      · exact hRHS0
    have hUm1 : U (m + 1) ≤ RHS := by
      have h1 := le_mul_of_one_le_left (hU_nn (m + 1)) (by linarith [hb0 m] : 1 ≤ 1 + b m)
      have h2 := (hE_shell m hm).1; have h3 : 0 ≤ b m * U 0 := mul_nonneg (hb0 m) (hU_nn 0)
      dsimp only [RHS]; linarith
    dsimp only [U]; rw [shellUpper_of_lt S M_bot hm]; exact max_le hSm hUm1
  let P_seq : ℕ → ℝ := fun j ↦ ∏ i ∈ Finset.range j, (1 + b i)
  have hP_le_exp : ∀ j ≤ K, P_seq j ≤ Real.exp (3 / 5) := fun j _ ↦
    prod_one_add_shell_le_exp hb0 hb_lt j
  have hP_lt2 : ∀ j ≤ K, P_seq j ≤ 2 := fun j hj ↦
    ((hP_le_exp j hj).trans_lt exp_three_fifths_lt_two).le
  have hunroll := shell_unroll (fun m _ ↦ hb0 m) hstep K le_rfl; dsimp only at hunroll
  change U 0 ≤ (∑ m ∈ Finset.range K, P_seq m * E_shell m) + P_seq K * U K +
    (P_seq K - 1) * U 0 at hunroll
  rw [show U K = M_bot from shellUpper_of_ge S M_bot le_rfl] at hunroll
  have hU0_bound : U 0 ≤ (2 - Real.exp (3 / 5))⁻¹ *
      (2 * M_bot + 2 * ∑ m ∈ Finset.range K, E_shell m) := by
    have h2 := mul_le_mul_of_nonneg_right (hP_lt2 K le_rfl) hM0
    have h3 : ∑ m ∈ Finset.range K, P_seq m * E_shell m ≤ 2 * ∑ m ∈ Finset.range K, E_shell m := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right
        (hP_lt2 m (Finset.mem_range.mp hm).le) (hE_shell m (Finset.mem_range.mp hm)).1
    have h4 := mul_le_mul_of_nonneg_right (sub_le_sub_left (hP_le_exp K le_rfl) 2) (hU_nn 0)
    rw [← div_eq_inv_mul, le_div_iff₀' (sub_pos.mpr exp_three_fifths_lt_two)]; linarith
  have hA1 : 1 ≤ ‖φ‖ := norm_boundary_ge_one hφ
  have hT_sup := nonlocalOp_supNorm_le_of_shell hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero e K hK S hS_le hS_nn
  have hsup_U0 : e.1.supNorm ≤ E_top + 2 * ‖φ‖ * U 0 := by
    refine e.1.supNorm_le (add_nonneg hE_top0 (mul_nonneg (by positivity) (hU_nn 0))) fun t ↦ ?_
    by_cases hq_case : min (t : ℝ) (1 - t) ≤ q
    · have hle := abs_apply_le_shellUpper e q K hK S hS_le (Nat.zero_le K) t
        (by simpa only [pow_zero, mul_one] using hq_case)
      have h2φ := le_mul_of_one_le_left (hU_nn 0) (by linarith : 1 ≤ 2 * ‖φ‖); linarith
    · push Not at hq_case
      have hPT := ((projOp zero_lt_one N hN hγ_lt.le
        (nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ e.1)).abs_apply_le_supNorm t).trans
        ((projOp_supNorm_le zero_lt_one N hN hγ_lt.le _).trans hT_sup)
      have he_t := DFunLike.congr_fun he t; rw [HolderInterval.add_apply] at he_t
      have htri : |e.1 t| ≤ |r t| + |projOp zero_lt_one N hN hγ_lt.le
          (nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ e.1) t| := by rw [he_t]; exact abs_add_le _ _
      linarith [hE_top t hq_case]
  exact (hsup_U0.trans (add_le_add_right (mul_le_mul_of_nonneg_left hU0_bound (by positivity))
    E_top)).trans_eq (by dsimp only [M_bot]; ring)

/-- Logarithmic supremum-norm envelope for `e = r + P_h (T e)` in
`vanishingSubspace γ 0 1 zero_le_one`. -/
theorem supNorm_le_log_of_eq_add_projOp_nonlocalOp (N : ℕ) (hN : 0 < N)
    (e : vanishingSubspace γ 0 1 zero_le_one) (r : HolderInterval γ 0 1)
    (he : (e : HolderInterval γ 0 1) =
      r + projOp zero_lt_one N hN hγ_lt.le (nonlocalOp φ φ₁ φ₂ hφ₁ hφ₂ e.1)) :
    e.1.supNorm ≤
      (1 + 4 * ‖φ‖ * (2 - Real.exp (3 / 5))⁻¹ * (Real.log (8 / 3))⁻¹) *
          (1 + Real.log (N : ℝ)) * r.supNorm +
        (4 * ‖φ‖ * (2 - Real.exp (3 / 5))⁻¹ * (2 : ℝ) ^ (γ : ℝ)) *
          ‖e.1‖ * (1 / (N : ℝ)) ^ (γ : ℝ) := by
  let K := Nat.ceil (Real.log (N : ℝ) / Real.log (8 / 3))
  obtain ⟨hK_le, hK_log⟩ := ceil_log_ratio_spec (le_max_of_le_left φ₁.seminorm_nonneg)
    (shell_contraction_bounds hγ_lt hφ₁ hφ hφ₂_zero hcontr).1 hN
  have hshell := supNorm_le_of_shell_bound hγ0 hγ_lt hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr N hN e r
    he K hK_le r.supNorm r.supNorm_nonneg (fun t _ ↦ r.abs_apply_le_supNorm t)
    (fun _ ↦ r.supNorm) (fun _ _ ↦ ⟨r.supNorm_nonneg, fun t _ _ ↦ r.abs_apply_le_supNorm t⟩)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    show (2 / (N : ℝ)) ^ (γ : ℝ) = (2 : ℝ) ^ (γ : ℝ) * (1 / (N : ℝ)) ^ (γ : ℝ) by
      rw [show 2 / (N : ℝ) = 2 * (1 / (N : ℝ)) by ring, Real.mul_rpow (by norm_num)
        (by positivity)]] at hshell
  have hexp_pos : 0 < 2 - Real.exp (3 / 5) := sub_pos.mpr exp_three_fifths_lt_two
  have hr_term := le_mul_of_one_le_left r.supNorm_nonneg
    (le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr hN)))
  have hK_term := (by ring : 2 * ‖φ‖ * (2 - Real.exp (3 / 5))⁻¹ * (2 * ((K : ℝ) * r.supNorm)) =
      (4 * ‖φ‖ * (2 - Real.exp (3 / 5))⁻¹) * ((K : ℝ) * r.supNorm)) ▸
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_log r.supNorm_nonneg)
      (by positivity)).trans_eq (by ring : (4 * ‖φ‖ * (2 - Real.exp (3 / 5))⁻¹) *
      (((Real.log (8 / 3))⁻¹ * (1 + Real.log (N : ℝ))) * r.supNorm) = (4 * ‖φ‖ *
      (2 - Real.exp (3 / 5))⁻¹ * (Real.log (8 / 3))⁻¹) * (1 + Real.log (N : ℝ)) * r.supNorm)
  linarith

private lemma supNorm_sub_collocationApprox_combine (N : ℕ) (hN : 0 < N)
    (k : vanishingSubspace γ 0 1 zero_le_one) {Ar Ae : ℝ}
    (hr : ((nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
        (contraction_lt_one_of_collocation hcontr) k).1 -
      projOp zero_lt_one N hN hγ_lt.le
        (nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
          (contraction_lt_one_of_collocation hcontr) k).1).supNorm ≤ Ar)
    (he : ‖(nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
        (contraction_lt_one_of_collocation hcontr) k).1 -
      (collocationApprox hγ_lt.le N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k).1‖ ≤ Ae) :
    ((nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
        (contraction_lt_one_of_collocation hcontr) k).1 -
      (collocationApprox hγ_lt.le N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k).1).supNorm ≤
      (1 + 4 * ‖φ‖ * (2 - Real.exp (3 / 5))⁻¹ * (Real.log (8 / 3))⁻¹) *
          (1 + Real.log (N : ℝ)) * Ar +
        (4 * ‖φ‖ * (2 - Real.exp (3 / 5))⁻¹ * (2 : ℝ) ^ (γ : ℝ)) *
          Ae * (1 / (N : ℝ)) ^ (γ : ℝ) := by
  obtain ⟨hC0_pos, hC1_pos, _⟩ := shell_envelope_constants_pos hφ hcontr
  let f := nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
    (contraction_lt_one_of_collocation hcontr) k
  let f_h := collocationApprox hγ_lt.le N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k
  have hlog := supNorm_le_log_of_eq_add_projOp_nonlocalOp hγ0 hγ_lt hφ₁ hφ₂ hφ hφ₁_one
    hφ₂_zero hcontr N hN (f - f_h) (f.1 - projOp zero_lt_one N hN hγ_lt.le f.1)
    (sub_collocationApprox_eq_add hγ_lt.le N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k)
  change ((f - f_h : vanishingSubspace γ 0 1 zero_le_one).1).supNorm ≤ _
  exact hlog.trans (add_le_add (mul_le_mul_of_nonneg_left hr (mul_nonneg hC0_pos.le
    (add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hN)))))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC1_pos.le) (by positivity)))

/-- Repaired uniform convergence (`k = 0`, `β = γ`): for `0 < γ < 1` under the collocation
contraction condition, there exists `C > 0` independent of `N` and `k` such that
`‖f - f_h‖_∞ ≤ C * (1 + log N) * (1 / N) ^ γ * ‖f‖_γ`. -/
theorem supNorm_sub_collocationApprox_le_log_k0 :
    ∃ C > 0, ∀ (N : ℕ) (hN : 0 < N) (k : vanishingSubspace γ 0 1 zero_le_one),
      ((nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
          (contraction_lt_one_of_collocation hcontr) k).1 -
        (collocationApprox hγ_lt.le N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k).1).supNorm ≤
        C * (1 + Real.log (N : ℝ)) * (1 / (N : ℝ)) ^ (γ : ℝ) *
          ‖(nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
            (contraction_lt_one_of_collocation hcontr) k).1‖ := by
  obtain ⟨hC0_pos, hC1_pos, _⟩ := shell_envelope_constants_pos hφ hcontr
  change 0 < shellC0 φ at hC0_pos; change 0 < shellC1 φ at hC1_pos
  have hCH_pos := shellCH_pos hcontr 2
  refine ⟨shellC0 φ * (2 : ℝ) ^ (-(γ : ℝ)) + shellC1 φ * shellCH φ φ₁ φ₂ 2, by positivity,
    fun N hN k ↦ ?_⟩
  let f := nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
    (contraction_lt_one_of_collocation hcontr) k
  have hr_bd : (f.1 - projOp zero_lt_one N hN hγ_lt.le f.1).supNorm ≤
      (2 : ℝ) ^ (-(γ : ℝ)) * (1 / (N : ℝ)) ^ (γ : ℝ) * ‖f.1‖ := by
    rw [show (f.1 - projOp zero_lt_one N hN hγ_lt.le f.1).supNorm = (projOp zero_lt_one N hN
      hγ_lt.le f.1 - f.1).supNorm by rw [← HolderInterval.supNorm_neg]; congr 1; ring]
    exact supNorm_projOp_sub_le_k0 hγ0 hγ_lt.le N hN f.1
  have hcomb := supNorm_sub_collocationApprox_combine hγ0 hγ_lt hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
    hcontr N hN k hr_bd (norm_sub_collocationApprox_le_k0_self hγ0 hγ_lt.le N hN hφ₁ hφ₂ hφ
      hφ₁_one hφ₂_zero hcontr k)
  have hmul := supNorm_log_self_mul (C0 := shellC0 φ) (C1 := shellC1 φ) (c := (2 : ℝ) ^ (-(γ : ℝ)))
    (CH := shellCH φ φ₁ φ₂ 2) (A := 1) (B := (1 / (N : ℝ)) ^ (γ : ℝ))
    (Real.log_nonneg (Nat.one_le_cast.mpr hN)) hC1_pos.le hCH_pos.le zero_le_one (by positivity)
    (norm_nonneg f.1)
  dsimp only [shellC0, shellC1, shellCH] at hmul ⊢; simp only [one_mul, mul_one] at hmul ⊢
  exact hcomb.trans hmul

/-- Repaired uniform convergence (`k = 1`, `β = γ`): for `0 < γ < 1` under the collocation
contraction condition, there exists `C > 0` independent of `N`, `k`, and `f_1` such that
`‖f - f_h‖_∞ ≤ C * (1 + log N) * (1 / N) ^ (1 + γ) * ‖f_1‖_{1,γ}`. -/
theorem supNorm_sub_collocationApprox_le_log_k1 :
    ∃ C > 0, ∀ (N : ℕ) (hN : 0 < N) (k : vanishingSubspace γ 0 1 zero_le_one)
      (f_1 : C1HolderInterval γ (zero_lt_one' ℝ)),
      f_1.toFun = (nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
        (contraction_lt_one_of_collocation hcontr) k).1 →
      ((nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
          (contraction_lt_one_of_collocation hcontr) k).1 -
        (collocationApprox hγ_lt.le N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k).1).supNorm ≤
        C * (1 + Real.log (N : ℝ)) * (1 / (N : ℝ)) ^ (1 + (γ : ℝ)) * ‖f_1‖ := by
  obtain ⟨hC0_pos, hC1_pos, _⟩ := shell_envelope_constants_pos hφ hcontr
  change 0 < shellC0 φ at hC0_pos; change 0 < shellC1 φ at hC1_pos
  have hCH_pos := shellCH_pos hcontr 1
  refine ⟨shellC0 φ * (2 : ℝ) ^ (-2 : ℝ) + shellC1 φ * shellCH φ φ₁ φ₂ 1, by positivity,
    fun N hN k f_1 hf ↦ ?_⟩
  let f := nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
    (contraction_lt_one_of_collocation hcontr) k
  have hr_bd : (f.1 - projOp zero_lt_one N hN hγ_lt.le f.1).supNorm ≤
      (2 : ℝ) ^ (-2 : ℝ) * (1 / (N : ℝ)) ^ (1 + (γ : ℝ)) * ‖f_1‖ := by
    rw [show (f.1 - projOp zero_lt_one N hN hγ_lt.le f.1).supNorm = (projOp zero_lt_one N hN
      hγ_lt.le f_1.toFun - f_1.toFun).supNorm by
      rw [← HolderInterval.supNorm_neg]; congr 1; rw [hf]; ring]
    exact supNorm_projOp_sub_le_k1 hγ0 hγ_lt.le N hN f_1
  have hcomb := supNorm_sub_collocationApprox_combine hγ0 hγ_lt hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
    hcontr N hN k hr_bd (norm_sub_collocationApprox_le_k1_self hγ0 hγ_lt.le N hN hφ₁ hφ₂ hφ
      hφ₁_one hφ₂_zero hcontr k f_1 hf)
  have h1N_pos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have hmul := supNorm_log_self_mul (C0 := shellC0 φ) (C1 := shellC1 φ) (c := (2 : ℝ) ^ (-2 : ℝ))
    (CH := shellCH φ φ₁ φ₂ 1) (A := 1 / (N : ℝ)) (B := (1 / (N : ℝ)) ^ (γ : ℝ))
    (Real.log_nonneg (Nat.one_le_cast.mpr hN)) hC1_pos.le hCH_pos.le h1N_pos.le (by positivity)
    (norm_nonneg f_1)
  rw [rpow_one_add_eq h1N_pos] at hmul; dsimp only [shellC0, shellC1, shellCH] at hmul ⊢
  exact hcomb.trans hmul

/-- Log-free uniform convergence (`k = 1`, `0 < γ < 1`, `γ < β`): when the exact solution
belongs to `C1HolderInterval β (zero_lt_one' ℝ)` with `γ < β`, there exists `C > 0` independent of
`N`, `k`, and `f_1` such that `‖f - f_h‖_∞ ≤ C * (1 / N) ^ (1 + γ) * ‖f_1‖_{1,β}`. -/
theorem supNorm_sub_collocationApprox_le_of_lt_exponent_k1 {β : ℝ≥0} (hγβ : γ < β) :
    ∃ C > 0, ∀ (N : ℕ) (hN : 0 < N) (k : vanishingSubspace γ 0 1 zero_le_one)
      (f_1 : C1HolderInterval β (zero_lt_one' ℝ)),
      f_1.toHolderInterval hγ0 hγ_lt.le =
        (nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
          (contraction_lt_one_of_collocation hcontr) k).1 →
      ((nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
          (contraction_lt_one_of_collocation hcontr) k).1 -
        (collocationApprox hγ_lt.le N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k).1).supNorm ≤
        C * (1 / (N : ℝ)) ^ (1 + (γ : ℝ)) * ‖f_1‖ := by
  have hβ0 : 0 < β := hγ0.trans hγβ
  have hδ : (0 : ℝ) < (β : ℝ) - γ := sub_pos.mpr (by exact_mod_cast hγβ)
  obtain ⟨hC0_pos, hC1_pos, _⟩ := shell_envelope_constants_pos hφ hcontr
  change 0 < shellC0 φ at hC0_pos; change 0 < shellC1 φ at hC1_pos
  have hCH_pos := shellCH_pos hcontr 1
  refine ⟨shellC0 φ * (2 : ℝ) ^ (-2 : ℝ) * (1 + ((β : ℝ) - γ)⁻¹) +
    shellC1 φ * shellCH φ φ₁ φ₂ 1, by positivity, fun N hN k f_1 hf ↦ ?_⟩
  let f := nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
    (contraction_lt_one_of_collocation hcontr) k
  have hr_bd : (f.1 - projOp zero_lt_one N hN hγ_lt.le f.1).supNorm ≤
      (2 : ℝ) ^ (-2 : ℝ) * (1 / (N : ℝ)) ^ (1 + (β : ℝ)) * ‖f_1‖ := by
    rw [show (f.1 - projOp zero_lt_one N hN hγ_lt.le f.1).supNorm = (projOp zero_lt_one N hN
      hγ_lt.le (f_1.toHolderInterval hγ0 hγ_lt.le) - f_1.toHolderInterval hγ0 hγ_lt.le).supNorm by
      rw [← HolderInterval.supNorm_neg]; congr 1; rw [hf]; ring]
    exact supNorm_projOp_toHolderInterval_sub_le_k1 hβ0 hγ0 hγ_lt.le N hN f_1
  have h1N_pos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have he_bd : ‖f.1 - (collocationApprox hγ_lt.le N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
      hcontr k).1‖ ≤ shellCH φ φ₁ φ₂ 1 * (1 / (N : ℝ)) * ‖f_1‖ := by
    have hpow_le : (1 / (N : ℝ)) ^ (1 + (β : ℝ) - γ) ≤ 1 / (N : ℝ) := by
      rw [show 1 + (β : ℝ) - γ = 1 + ((β : ℝ) - γ) by ring, Real.rpow_add h1N_pos, Real.rpow_one]
      exact mul_le_of_le_one_right h1N_pos.le (Real.rpow_le_one h1N_pos.le
        (div_le_self zero_le_one (Nat.one_le_cast.mpr hN)) hδ.le)
    exact (norm_sub_collocationApprox_le_k1 hβ0 hγ0 hγ_lt.le N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
      hcontr k f_1 hf).trans (by dsimp only [shellCH]; gcongr)
  have hcomb := supNorm_sub_collocationApprox_combine hγ0 hγ_lt hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
    hcontr N hN k hr_bd (by dsimp only [shellCH] at he_bd; exact he_bd)
  have h1_le := supNorm_kill_log_rpow hN hC0_pos.le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-2 : ℝ))
    hδ (norm_nonneg f_1) (β := 1 + (β : ℝ))
  rw [show 1 + (β : ℝ) - ((β : ℝ) - γ) = 1 + (γ : ℝ) by ring] at h1_le
  have h2_le : shellC1 φ * (shellCH φ φ₁ φ₂ 1 * (1 / (N : ℝ)) * ‖f_1‖) * (1 / (N : ℝ)) ^ (γ : ℝ) =
      shellC1 φ * shellCH φ φ₁ φ₂ 1 * (1 / (N : ℝ)) ^ (1 + (γ : ℝ)) * ‖f_1‖ := by
    rw [show shellC1 φ * (shellCH φ φ₁ φ₂ 1 * (1 / (N : ℝ)) * ‖f_1‖) * (1 / (N : ℝ)) ^ (γ : ℝ) =
      shellC1 φ * shellCH φ φ₁ φ₂ 1 * ((1 / (N : ℝ)) * (1 / (N : ℝ)) ^ (γ : ℝ)) * ‖f_1‖ by ring,
      rpow_one_add_eq h1N_pos]
  dsimp only [shellC0, shellC1, shellCH] at h1_le h2_le ⊢; linarith

end UniformEnvelope

/-- Log-free uniform convergence (`k = 0`, `0 < γ < β ≤ 1`): when the exact solution belongs to
`HolderInterval β 0 1` with `γ < β ≤ 1`, there exists `C > 0` independent of `N`, `k`, and `f_β`
such that `‖f - f_h‖_∞ ≤ C * (1 / N) ^ γ * ‖f_β‖_β`. -/
theorem supNorm_sub_collocationApprox_le_of_lt_exponent_k0 {γ β : ℝ≥0} (hγ0 : 0 < γ)
    (hγβ : γ < β) (hβ1 : β ≤ 1) {φ : HolderInterval γ 0 1} {φ₁ φ₂ : HolderInterval 1 0 1}
    (hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1) (hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1)
    (hφ : φ ∈ boundarySet γ 0 1 zero_le_one)
    (hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1)
    (hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0)
    (hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) <
      (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))⁻¹) :
    ∃ C > 0, ∀ (N : ℕ) (hN : 0 < N) (k : vanishingSubspace γ 0 1 zero_le_one)
      (f_β : HolderInterval β 0 1),
      HolderInterval.ofExponentLe hγβ.le f_β = (nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
          (contraction_lt_one_of_collocation hcontr) k).1 →
      ((nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
          (contraction_lt_one_of_collocation hcontr) k).1 -
        (collocationApprox (hγβ.le.trans hβ1) N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k).1).supNorm
        ≤ C * (1 / (N : ℝ)) ^ (γ : ℝ) * ‖f_β‖ := by
  have hγ_lt : γ < 1 := hγβ.trans_le hβ1
  have hδ : (0 : ℝ) < (β : ℝ) - γ := sub_pos.mpr (by exact_mod_cast hγβ)
  obtain ⟨hC0_pos, hC1_pos, _⟩ := shell_envelope_constants_pos hφ hcontr
  change 0 < shellC0 φ at hC0_pos; change 0 < shellC1 φ at hC1_pos
  have hCH_pos := shellCH_pos hcontr 2
  refine ⟨shellC0 φ * (2 : ℝ) ^ (-(β : ℝ)) * (1 + ((β : ℝ) - γ)⁻¹) +
    shellC1 φ * shellCH φ φ₁ φ₂ 2, by positivity, fun N hN k f_β hf ↦ ?_⟩
  let f := nonhomogeneousSolver hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
    (contraction_lt_one_of_collocation hcontr) k
  have hr_bd := supNorm_projOp_ofExponentLe_sub_le hγ0 hγβ.le hβ1 N hN f.1 f_β hf
  have h1N_pos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have he_bd : ‖f.1 - (collocationApprox hγ_lt.le N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
      hcontr k).1‖ ≤ shellCH φ φ₁ φ₂ 2 * ‖f_β‖ := by
    have hpow_le1 : (1 / (N : ℝ)) ^ ((β : ℝ) - γ) ≤ 1 :=
      Real.rpow_le_one h1N_pos.le (div_le_self zero_le_one (Nat.one_le_cast.mpr hN)) hδ.le
    exact (norm_sub_collocationApprox_le_k0 hγ0 hγβ.le hβ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
      hcontr k f_β hf).trans ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right
      hCH_pos.le hpow_le1) (norm_nonneg _)).trans_eq (by ring))
  have hcomb := supNorm_sub_collocationApprox_combine hγ0 hγ_lt hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
    hcontr N hN k hr_bd (by dsimp only [shellCH] at he_bd; exact he_bd)
  have h1_le := supNorm_kill_log_rpow hN hC0_pos.le
    (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(β : ℝ))) hδ (norm_nonneg f_β) (β := (β : ℝ))
  rw [show (β : ℝ) - ((β : ℝ) - γ) = (γ : ℝ) by ring] at h1_le
  dsimp only [shellC0, shellC1, shellCH] at h1_le ⊢; linarith

end ShellEnvelopeAndUniformConvergence

/-! ### 4. Concrete Nontrivial Witness -/

section Witness

/-- Concrete nontrivial witness inhabiting the collocation contraction condition, unique
collocation solvability, and convergence on `γ = 1 / 2` with `φ(t) = t`,
`φ₁(t) = (1 / 144) * t + 143 / 144`, and `φ₂(t) = (1 / 144) * t` (contraction constant
`1 / 3 < (1 + √2)⁻¹`), verified on `bubbleC1Interval` with right-hand side `k := f - T f`. -/
theorem inhabited_collocation_witness :
    let γ : ℝ≥0 := 1 / 2
    let hγ0 : 0 < γ := by norm_num
    let hγ1 : γ ≤ 1 := by norm_num
    let φ : HolderInterval γ 0 1 := idInterval γ hγ0 hγ1
    let φ₁ : HolderInterval 1 0 1 := affineInterval (1 / 144) (143 / 144)
    let φ₂ : HolderInterval 1 0 1 := affineInterval (1 / 144) 0
    have hφ₁ : ∀ t, φ₁ t ∈ Set.Icc (0 : ℝ) 1 := by
      have h143 : (143 / 144 : ℝ) = 1 - 1 / 144 := by norm_num
      simpa only [φ₁, h143] using affineInterval_right_mem_Icc
        (by norm_num : (0 : ℝ) ≤ 1 / 144) (by norm_num : (1 / 144 : ℝ) ≤ 1)
    have hφ₂ : ∀ t, φ₂ t ∈ Set.Icc (0 : ℝ) 1 :=
      affineInterval_left_mem_Icc (by norm_num) (by norm_num)
    have hφ : φ ∈ boundarySet γ 0 1 zero_le_one := idInterval_mem_boundarySet γ hγ0 hγ1
    have hφ₁_one : φ₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1 := by
      simp [φ₁, affineInterval_apply]; norm_num
    have hφ₂_zero : φ₂ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 := by
      simp [φ₂, affineInterval_apply]
    let f_bub : C1HolderInterval γ (zero_lt_one' ℝ) := bubbleC1Interval γ hγ0 hγ1
    let f : vanishingSubspace γ 0 1 zero_le_one :=
      ⟨f_bub.toFun, bubbleInterval_mem_vanishingSubspace γ hγ0 hγ1⟩
    let k : vanishingSubspace γ 0 1 zero_le_one :=
      f - nonlocalOpVanishing φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero f
    ∃ hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
        (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) <
        (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))⁻¹,
      f_bub.toFun ≠ 0 ∧
      (∀ (N : ℕ) (hN : 0 < N), ∃! f_h : vanishingSubspace γ 0 1 zero_le_one,
        IsCollocationApprox hγ1 N hN φ φ₁ φ₂ hφ₁ hφ₂ k.1 f_h.1 ∧
          f_h = collocationApprox hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k) ∧
      (∃ C > 0, ∀ (N : ℕ) (hN : 0 < N),
        (f_bub.toFun -
          (collocationApprox hγ1 N hN hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero hcontr k).1).supNorm ≤
          C * (1 + Real.log (N : ℝ)) * (1 / (N : ℝ)) ^ (1 + (γ : ℝ)) * ‖f_bub‖) := by
  intro γ hγ0 hγ1 φ φ₁ φ₂ hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero f_bub f k
  have hγ_lt : γ < 1 := by norm_num [γ]
  have hγcoe : (γ : ℝ) = 1 / 2 := by norm_num [γ]
  have hcontr : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
      (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) <
      (1 + (2 : ℝ) ^ (1 - (γ : ℝ)))⁻¹ := by
    have hφ₁_norm : ‖φ₁‖ = 1 := by
      simpa only [φ₁, show (143 / 144 : ℝ) = 1 - 1 / 144 by norm_num] using
        norm_affineInterval_right (by norm_num : (0 : ℝ) ≤ 1 / 144) (by norm_num)
    have hsqrt144 : (1 / 144 : ℝ) ^ (γ : ℝ) = 1 / 12 := by
      rw [hγcoe, ← Real.sqrt_eq_rpow, show (1 / 144 : ℝ) = (1 / 12) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hlhs : 2 * ‖φ‖ * (‖φ₂‖ ^ (γ : ℝ) +
        (‖φ₁‖ - φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ^ (γ : ℝ)) = 1 / 3 := by
      rw [norm_idInterval γ hγ0 hγ1, norm_affineInterval_left (by norm_num), hφ₁_norm,
        show φ₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 143 / 144 by simp [φ₁,
          affineInterval_apply], show (1 : ℝ) - 143 / 144 = 1 / 144 by norm_num, hsqrt144]
      norm_num
    have h2eq : (2 : ℝ) ^ (1 - (γ : ℝ)) = Real.sqrt 2 := by
      rw [hγcoe, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    have hsqrt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [hlhs, h2eq, one_div, inv_lt_inv₀ (by positivity) (by positivity)]; linarith
  have hf_ne : f_bub.toFun ≠ 0 := fun h0 ↦ by
    have hval := DFunLike.congr_fun h0 ⟨1 / 2, by norm_num⟩
    simp only [f_bub, C1HolderInterval.toFun_apply, bubbleC1Interval_apply,
      HolderInterval.zero_apply] at hval
    norm_num at hval
  have hf_sol := ((eq_nonlocalOpVanishing_add_iff hφ₁ hφ₂ hφ hφ₁_one hφ₂_zero
    (contraction_lt_one_of_collocation hcontr) f k).mp (by dsimp only [k]; abel)).symm
  obtain ⟨C, hC_pos, hC⟩ := supNorm_sub_collocationApprox_le_log_k1 hγ0 hγ_lt hφ₁ hφ₂ hφ
    hφ₁_one hφ₂_zero hcontr
  exact ⟨hcontr, hf_ne, fun N hN ↦ existsUnique_collocationApprox hγ1 N hN hφ₁ hφ₂ hφ
    hφ₁_one hφ₂_zero hcontr k, C, hC_pos,
    fun N hN ↦ by simpa only [hf_sol] using hC N hN k f_bub (by rw [hf_sol])⟩

end Witness

end Papers.arxiv_2502_15324

end
