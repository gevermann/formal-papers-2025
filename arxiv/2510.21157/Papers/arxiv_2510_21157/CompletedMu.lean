module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Garvan, Avi Mukhopadhyay,
   "Transformation of Third Order Mock Theta Functions and New $q$-Series Identities",
   arXiv:2510.21157, https://arxiv.org/abs/2510.21157. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21157.ZwegersTheta
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Elliptic, Inversion, Swap, and $T$-Transformation Properties of $\widetilde{\mu}(u, v; \tau)$

Formalization of Section 2 (`propo:mutwidprops`, parts (a), (b) $T$-transformation, and (c)
inversion and swap symmetry) of Frank Garvan and Avi Mukhopadhyay, *Transformation of third order
mock theta functions and new $q$-series identities* (`arXiv:2510.21157`):

- Elliptic transformation laws of $\widetilde{\mu}(u, v; \tau)$ under full lattice shifts
  $(u, v) \mapsto (u + k\tau + l, v + m\tau + n)$ (`propo:mutwidprops` (a)).
- $T$-transformation $\widetilde{\mu}(u, v; \tau + 1) = e^{-\pi i / 4} \widetilde{\mu}(u, v; \tau)$
  (`propo:mutwidprops` (b)).
- Inversion symmetry $\widetilde{\mu}(-u, -v; \tau) = \widetilde{\mu}(u, v; \tau)$ and swap
  symmetry $\widetilde{\mu}(v, u; \tau) = \widetilde{\mu}(u, v; \tau)$ (`propo:mutwidprops` (c)).

## Main declarations

* `Papers.arxiv_2510_21157.completedMu_add_lattice`: Proposition 2.2(a).
* `Papers.arxiv_2510_21157.completedMu_add_one_tau`: Proposition 2.2(b) $T$-transformation.
* `Papers.arxiv_2510_21157.completedMu_neg`: Proposition 2.2(c) inversion symmetry.
* `Papers.arxiv_2510_21157.appellLerchMu_swap`,
  `Papers.arxiv_2510_21157.completedMu_swap`: Proposition 2.2(c) swap symmetry.

## Source correspondence

Corresponds to Section 2 (`propo:mutwidprops`, lines 353–381) of
`MockThetaWWatson.tex` (`arXiv:2510.21157`).

## Formalization Notes

None.
-/

public section

open Complex Filter Topology
open scoped Real

namespace Papers.arxiv_2510_21157

/-! ### 1. Convergence and Lattice Shifts of $\mu(u, v; \tau)$ and $\widetilde{\mu}(u, v; \tau)$ -/

private lemma exp_int_mul_two_pi_I (n : ℤ) : Complex.exp ((n : ℂ) * (2 * π * I)) = 1 := by
  rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

private lemma exp_int_mul_pi_I (n : ℤ) : Complex.exp ((n : ℂ) * (π * I)) = (-1 : ℂ) ^ n := by
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma exp_pi_I_div_two : Complex.exp (π * I / 2) = I := by
  rw [show π * I / 2 = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]; simp

/-- Individual term of the Appell–Lerch series $\mu(u, v; \tau)$. -/
noncomputable def appellMuTerm (u v τ : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) /
    (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * u))

/-- Uniform positive lower bound on $|1 - e^{2\pi i n \tau + 2\pi i u}|$ when
$u \notin \mathbb{Z}\tau + \mathbb{Z}$. -/
lemma exists_lower_bound_one_sub_exp_lin {u τ : ℂ} (hτ : 0 < τ.im)
    (hu : ∀ m l : ℤ, u ≠ m * τ + l) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℤ, δ ≤ ‖1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * u)‖ := by
  let q : ℂ := Complex.exp (2 * π * I * τ)
  let z : ℂ := Complex.exp (2 * π * I * u)
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one hτ
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hzq : ∀ n : ℤ, z * q ^ n ≠ 1 := by
    intro n hn
    have hexp : Complex.exp (2 * π * I * (u + n * τ)) = 1 := by
      rw [show 2 * π * I * (u + (n : ℂ) * τ) = 2 * π * I * u + (n : ℂ) * (2 * π * I * τ) by ring,
        Complex.exp_add, Complex.exp_int_mul]
      exact hn
    rw [Complex.exp_eq_one_iff] at hexp
    obtain ⟨l, hl⟩ := hexp
    apply hu (-n) l
    have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have hlin : u + (n : ℂ) * τ = (l : ℂ) := mul_left_cancel₀ hpi (by linear_combination hl)
    push_cast; linear_combination hlin
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul ‖z‖))
    (1 / 2) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul ‖z⁻¹‖))
    (1 / 2) (by norm_num)
  let S : Finset ℤ := Finset.Icc (-(N₂ : ℤ)) N₁
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let m : ℝ := S.inf' hS_ne fun n ↦ ‖1 - z * q ^ n‖
  have hm : 0 < m := (Finset.lt_inf'_iff hS_ne).mpr fun n _ ↦
    norm_pos_iff.mpr (sub_ne_zero.mpr (hzq n).symm)
  have heq_term : ∀ n : ℤ,
      Complex.exp (2 * π * I * n * τ + 2 * π * I * u) = z * q ^ n := by
    intro n
    rw [show 2 * π * I * (n : ℂ) * τ + 2 * π * I * u =
        2 * π * I * u + (n : ℂ) * (2 * π * I * τ) by ring,
      Complex.exp_add, Complex.exp_int_mul]
  refine ⟨min m (1 / 2), lt_min hm (by norm_num), fun n ↦ ?_⟩
  rw [heq_term]
  by_cases hn : n ∈ S
  · exact (min_le_left _ _).trans (Finset.inf'_le _ hn)
  · refine (min_le_right _ _).trans ?_
    simp only [S, Finset.mem_Icc, not_and_or, not_le] at hn
    rcases hn with hlt | hgt
    · have hk : N₂ ≤ (-n).toNat := by omega
      have h := hN₂ (-n).toNat hk
      have hcast : (((-n).toNat : ℕ) : ℤ) = -n := Int.toNat_of_nonneg (by omega)
      rw [Real.dist_eq, abs_lt, ← zpow_natCast, hcast] at h
      have hinv : ‖(z * q ^ n)⁻¹‖ < 1 / 2 := by
        rw [norm_inv, norm_mul, norm_zpow, mul_inv, ← zpow_neg, ← norm_inv]; linarith
      have hpos : 0 < ‖z * q ^ n‖ := norm_pos_iff.mpr (mul_ne_zero hz (zpow_ne_zero _ hq0))
      have hgt2 : 2 < ‖z * q ^ n‖ := by
        rw [norm_inv, inv_lt_comm₀ hpos (by norm_num : (0 : ℝ) < 1 / 2)] at hinv; linarith
      calc (1 / 2 : ℝ) ≤ ‖z * q ^ n‖ - ‖(1 : ℂ)‖ := by linarith [norm_one (α := ℂ)]
        _ ≤ ‖z * q ^ n - 1‖ := norm_sub_norm_le _ _
        _ = ‖1 - z * q ^ n‖ := norm_sub_rev _ _
    · have hk : N₁ ≤ n.toNat := by omega
      have h := hN₁ n.toNat hk
      have hcast : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (by omega)
      rw [Real.dist_eq, abs_lt, ← zpow_natCast, hcast] at h
      have hzn : ‖z * q ^ n‖ < 1 / 2 := by rw [norm_mul, norm_zpow]; linarith
      calc (1 / 2 : ℝ) ≤ ‖(1 : ℂ)‖ - ‖z * q ^ n‖ := by linarith [norm_one (α := ℂ)]
        _ ≤ ‖1 - z * q ^ n‖ := norm_sub_norm_le _ _

private lemma summable_exp_quad_lin {τ : ℂ} (hτ : 0 < τ.im) (c : ℝ) :
    Summable fun n : ℤ ↦
      Real.exp (-(π * τ.im) * (n : ℝ) ^ 2 + (-(π * τ.im + 2 * π * c)) * (n : ℝ)) := by
  have hcomp := summable_exp_neg_mul_int_add_sq (mul_pos Real.pi_pos hτ)
    ((π * τ.im + 2 * π * c) / (2 * (π * τ.im)))
  have hpi_ne : π * τ.im ≠ 0 := (mul_pos Real.pi_pos hτ).ne'
  refine (hcomp.mul_left (Real.exp ((π * τ.im + 2 * π * c) ^ 2 /
    (4 * (π * τ.im))))).congr fun n ↦ ?_
  rw [← Real.exp_add]; congr 1; field_simp [hpi_ne]; ring

private lemma one_sub_exp_lin_ne_zero {u τ : ℂ} (hu : ∀ m l : ℤ, u ≠ m * τ + l) (n : ℤ) :
    1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * u) ≠ 0 := by
  intro hzero
  have heq1 : Complex.exp (2 * π * I * (u + (n : ℂ) * τ)) = 1 := by
    rw [show 2 * π * I * (u + (n : ℂ) * τ) = 2 * π * I * n * τ + 2 * π * I * u by ring]
    linear_combination -hzero
  obtain ⟨l, hl⟩ := Complex.exp_eq_one_iff.mp heq1
  apply hu (-n) l
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hlin : u + (n : ℂ) * τ = (l : ℂ) := mul_left_cancel₀ hpi (by linear_combination hl)
  push_cast; linear_combination hlin

/-- Absolute summability of the Appell–Lerch series for $\tau \in \mathbb{H}$ and
$u \notin \mathbb{Z}\tau + \mathbb{Z}$. -/
lemma summable_appellMuTerm {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu : ∀ m l : ℤ, u ≠ m * τ + l) :
    Summable (appellMuTerm u v τ) := by
  obtain ⟨δ, hδ, hlow⟩ := exists_lower_bound_one_sub_exp_lin hτ hu
  refine Summable.of_norm (((summable_exp_quad_lin hτ v.im).mul_left δ⁻¹).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  dsimp only [appellMuTerm]
  have hre : (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v).re =
      -(π * τ.im) * ((n : ℝ) ^ 2) + (-(π * τ.im + 2 * π * v.im)) * (n : ℝ) := by simp [sq]; ring
  rw [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp,
    hre, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hlow n)) (Real.exp_nonneg _)

/-- Evaluation of $\sum_{n \in \mathbb{Z}} (-1)^n e^{\pi i (n^2+n)\tau + 2\pi i n v}$ in terms of
Zwegers' Jacobi theta series $\vartheta(v; \tau)$. -/
lemma tsum_jacobi_sum_eq_jacobiThetaZwegers (v τ : ℂ) :
    (∑' n : ℤ, (-1 : ℂ) ^ n * Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v)) =
      -I * Complex.exp (-π * I * v - π * I * τ / 4) * jacobiThetaZwegers v τ := by
  rw [jacobiThetaZwegers_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hexp : π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
      2 * π * I * ((n : ℂ) + 1 / 2) * (v + 1 / 2) =
      (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) +
        (π * I * v + π * I * τ / 4) + (n : ℂ) * (π * I) + π * I / 2 := by ring
  rw [hexp, Complex.exp_add _ (π * I / 2), Complex.exp_add _ ((n : ℂ) * (π * I)),
    Complex.exp_add _ (π * I * v + π * I * τ / 4), exp_int_mul_pi_I, exp_pi_I_div_two]
  have hone : Complex.exp (π * I * v + π * I * τ / 4) *
      Complex.exp (-π * I * v - π * I * τ / 4) = 1 := by
    rw [← Complex.exp_add,
      show π * I * v + π * I * τ / 4 + (-π * I * v - π * I * τ / 4) = 0 by ring, Complex.exp_zero]
  calc (-1 : ℂ) ^ n * Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v)
      = (-I * I) * (Complex.exp (π * I * v + π * I * τ / 4) *
          Complex.exp (-π * I * v - π * I * τ / 4)) *
          ((-1 : ℂ) ^ n * Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v)) := by
        rw [hone]; ring_nf; simp [I_sq]
    _ = _ := by ring

/-- Periodicity $\mu(u + 1, v; \tau) = -\mu(u, v; \tau)$. -/
theorem appellLerchMu_add_one_left (u v τ : ℂ) :
    appellLerchMu (u + 1) v τ = -appellLerchMu u v τ := by
  rw [appellLerchMu_def, appellLerchMu_def,
    show π * I * (u + 1) = π * I * u + π * I by ring, Complex.exp_add, Complex.exp_pi_mul_I]
  have hsum : (∑' n : ℤ, (-1 : ℂ) ^ n *
      Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) /
      (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * (u + 1)))) =
      ∑' n : ℤ, (-1 : ℂ) ^ n *
        Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) /
        (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * u)) :=
    tsum_congr fun n ↦ by
      rw [show 2 * π * I * n * τ + 2 * π * I * (u + 1) =
        (2 * π * I * n * τ + 2 * π * I * u) + 2 * π * I by ring,
        Complex.exp_add (2 * π * I * n * τ + 2 * π * I * u), Complex.exp_two_pi_mul_I, mul_one]
  rw [hsum]; ring

/-- Periodicity $\mu(u, v + 1; \tau) = -\mu(u, v; \tau)$. -/
theorem appellLerchMu_add_one_right (u v τ : ℂ) :
    appellLerchMu u (v + 1) τ = -appellLerchMu u v τ := by
  rw [appellLerchMu_def, appellLerchMu_def, jacobiThetaZwegers_add_one]
  have hsum : (∑' n : ℤ, (-1 : ℂ) ^ n *
      Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * (v + 1)) /
      (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * u))) =
      ∑' n : ℤ, (-1 : ℂ) ^ n *
        Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) /
        (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * u)) :=
    tsum_congr fun n ↦ by
      rw [show π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * (v + 1) =
        (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) + (n : ℂ) * (2 * π * I) by ring,
        Complex.exp_add, exp_int_mul_two_pi_I, mul_one]
  rw [hsum]; ring

/-- Quasi-periodicity $\mu(u + \tau, v; \tau) = -e^{\pi i \tau + 2\pi i (u - v)} \mu(u, v; \tau)
- i e^{3\pi i \tau / 4 + \pi i (u - v)}$. -/
theorem appellLerchMu_add_tau_left {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu : ∀ m l : ℤ, u ≠ m * τ + l) (hv : ∀ m l : ℤ, v ≠ m * τ + l) :
    appellLerchMu (u + τ) v τ =
      -Complex.exp (π * I * τ + 2 * π * I * (u - v)) * appellLerchMu u v τ -
        I * Complex.exp (3 * π * I * τ / 4 + π * I * (u - v)) := by
  have hθ_ne : jacobiThetaZwegers v τ ≠ 0 := jacobiThetaZwegers_ne_zero hτ hv
  have hs1 := summable_appellMuTerm (v := v) hτ hu
  rw [appellLerchMu_def, appellLerchMu_def]
  have hshift : (∑' n : ℤ, (-1 : ℂ) ^ n *
      Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) /
      (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * (u + τ)))) =
      -Complex.exp (-2 * π * I * v) *
        ((Complex.exp (2 * π * I * u) * ∑' n : ℤ, appellMuTerm u v τ n) +
          ∑' n : ℤ, (-1 : ℂ) ^ n *
            Complex.exp (π * I * ((n : ℂ) ^ 2 - n) * τ + 2 * π * I * n * v)) := by
    rw [← (Equiv.subRight (1 : ℤ)).tsum_eq]
    simp only [Equiv.subRight_apply]
    have hterm : ∀ n : ℤ,
        (-1 : ℂ) ^ (n - 1) *
          Complex.exp (π * I * (((n - 1 : ℤ) : ℂ) ^ 2 + (n - 1 : ℤ)) * τ +
            2 * π * I * (n - 1 : ℤ) * v) /
          (1 - Complex.exp (2 * π * I * (n - 1 : ℤ) * τ + 2 * π * I * (u + τ))) =
        -Complex.exp (-2 * π * I * v) *
          (Complex.exp (2 * π * I * u) * appellMuTerm u v τ n +
            (-1 : ℂ) ^ n * Complex.exp (π * I * ((n : ℂ) ^ 2 - n) * τ + 2 * π * I * n * v)) := by
      intro n
      dsimp only [appellMuTerm]
      have hsign : (-1 : ℂ) ^ (n - 1) = -((-1 : ℂ) ^ n) := by
        rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one]; ring
      have hden : 2 * π * I * ((n - 1 : ℤ) : ℂ) * τ + 2 * π * I * (u + τ) =
          2 * π * I * n * τ + 2 * π * I * u := by push_cast; ring
      have h1_ne := one_sub_exp_lin_ne_zero hu n
      have hnum1 : Complex.exp (π * I * (((n - 1 : ℤ) : ℂ) ^ 2 + (n - 1 : ℤ)) * τ +
          2 * π * I * (n - 1 : ℤ) * v) =
          Complex.exp (-2 * π * I * v) *
            Complex.exp (π * I * ((n : ℂ) ^ 2 - n) * τ + 2 * π * I * n * v) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hnum2 : Complex.exp (π * I * ((n : ℂ) ^ 2 - n) * τ + 2 * π * I * n * v) =
          Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) *
            Complex.exp (-2 * π * I * n * τ) := by rw [← Complex.exp_add]; congr 1; ring
      have hsplit_exp : Complex.exp (-2 * π * I * n * τ) =
          Complex.exp (2 * π * I * u) +
            Complex.exp (-2 * π * I * n * τ) *
              (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * u)) := by
        have hprod : Complex.exp (-2 * π * I * n * τ) *
            Complex.exp (2 * π * I * n * τ + 2 * π * I * u) = Complex.exp (2 * π * I * u) := by
          rw [← Complex.exp_add]; congr 1; ring
        linear_combination hprod
      rw [hsign, hden, hnum1, hnum2]
      apply mul_right_cancel₀ h1_ne
      rw [div_mul_cancel₀ _ h1_ne, mul_assoc (-Complex.exp (-2 * π * I * v)), add_mul,
        mul_assoc (Complex.exp (2 * π * I * u)), div_mul_cancel₀ _ h1_ne]
      linear_combination -((-1 : ℂ) ^ n * Complex.exp (-2 * π * I * v) *
        Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) * hsplit_exp)
    have hs3 : Summable fun n : ℤ ↦
        (-1 : ℂ) ^ n * Complex.exp (π * I * ((n : ℂ) ^ 2 - n) * τ + 2 * π * I * n * v) := by
      refine Summable.of_norm ((summable_exp_quad_lin hτ (v.im - τ.im)).congr fun n ↦ ?_)
      have hre : (π * I * ((n : ℂ) ^ 2 - n) * τ + 2 * π * I * n * v).re =
          -(π * τ.im) * ((n : ℝ) ^ 2) + (-(π * τ.im + 2 * π * (v.im - τ.im))) * (n : ℝ) := by
        simp [sq]; ring
      simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp, hre]
    simp_rw [hterm]
    rw [tsum_mul_left, (hs1.mul_left _).tsum_add hs3, tsum_mul_left]
  have hjac_shift : (∑' n : ℤ, (-1 : ℂ) ^ n *
      Complex.exp (π * I * ((n : ℂ) ^ 2 - n) * τ + 2 * π * I * n * v)) =
      -Complex.exp (2 * π * I * v) *
        (-I * Complex.exp (-π * I * v - π * I * τ / 4) * jacobiThetaZwegers v τ) := by
    rw [← tsum_jacobi_sum_eq_jacobiThetaZwegers, ← (Equiv.addRight (1 : ℤ)).tsum_eq,
      ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [Equiv.coe_addRight]
    have hsign : (-1 : ℂ) ^ (n + 1) = -((-1 : ℂ) ^ n) := by
      rw [zpow_add₀ (by norm_num), zpow_one]; ring
    have hexp : π * I * (((n + 1 : ℤ) : ℂ) ^ 2 - (n + 1 : ℤ)) * τ +
        2 * π * I * (n + 1 : ℤ) * v =
        2 * π * I * v + (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) := by push_cast; ring
    rw [hsign, hexp, Complex.exp_add]; ring
  rw [hshift, hjac_shift]
  change Complex.exp (π * I * (u + τ)) / jacobiThetaZwegers v τ * _ =
    -Complex.exp (π * I * τ + 2 * π * I * (u - v)) *
      (Complex.exp (π * I * u) / jacobiThetaZwegers v τ * ∑' n : ℤ, appellMuTerm u v τ n) -
      I * Complex.exp (3 * π * I * τ / 4 + π * I * (u - v))
  have hexp1 : Complex.exp (π * I * (u + τ)) * (-Complex.exp (-2 * π * I * v)) *
      Complex.exp (2 * π * I * u) =
      -Complex.exp (π * I * τ + 2 * π * I * (u - v)) * Complex.exp (π * I * u) := by
    rw [mul_neg, ← Complex.exp_add, neg_mul, ← Complex.exp_add, neg_mul (Complex.exp _),
      ← Complex.exp_add]; congr 2; ring
  have hexp2 : Complex.exp (π * I * (u + τ)) * (-Complex.exp (-2 * π * I * v)) *
      (-Complex.exp (2 * π * I * v) * (-I * Complex.exp (-π * I * v - π * I * τ / 4))) =
      -I * Complex.exp (3 * π * I * τ / 4 + π * I * (u - v)) := by
    have hone : (-Complex.exp (-2 * π * I * v)) * (-Complex.exp (2 * π * I * v)) = 1 := by
      rw [neg_mul_neg, ← Complex.exp_add, show -2 * π * I * v + 2 * π * I * v = 0 by ring,
        Complex.exp_zero]
    calc Complex.exp (π * I * (u + τ)) * (-Complex.exp (-2 * π * I * v)) *
          (-Complex.exp (2 * π * I * v) * (-I * Complex.exp (-π * I * v - π * I * τ / 4)))
        = -I * ((-Complex.exp (-2 * π * I * v)) * (-Complex.exp (2 * π * I * v))) *
            (Complex.exp (π * I * (u + τ)) * Complex.exp (-π * I * v - π * I * τ / 4)) := by ring
      _ = -I * 1 * Complex.exp (3 * π * I * τ / 4 + π * I * (u - v)) := by
          rw [hone, ← Complex.exp_add]; congr 2; ring
      _ = _ := by ring
  apply mul_right_cancel₀ hθ_ne
  rw [sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hθ_ne,
    mul_assoc (-Complex.exp (π * I * τ + 2 * π * I * (u - v))),
    div_mul_eq_mul_div, div_mul_cancel₀ _ hθ_ne]
  linear_combination (∑' n : ℤ, appellMuTerm u v τ n) * hexp1 + jacobiThetaZwegers v τ * hexp2

/-- Quasi-periodicity $\mu(u, v + \tau; \tau) = -e^{\pi i \tau - 2\pi i (u - v)} \mu(u, v; \tau)
- i e^{3\pi i \tau / 4 - \pi i (u - v)}$. -/
theorem appellLerchMu_add_tau_right {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu : ∀ m l : ℤ, u ≠ m * τ + l) (hv : ∀ m l : ℤ, v ≠ m * τ + l) :
    appellLerchMu u (v + τ) τ =
      -Complex.exp (π * I * τ - 2 * π * I * (u - v)) * appellLerchMu u v τ -
        I * Complex.exp (3 * π * I * τ / 4 - π * I * (u - v)) := by
  have hθ_ne : jacobiThetaZwegers v τ ≠ 0 := jacobiThetaZwegers_ne_zero hτ hv
  have hs1 := summable_appellMuTerm (v := v) hτ hu
  have hs_jac : Summable fun n : ℤ ↦
      (-1 : ℂ) ^ n * Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) := by
    refine Summable.of_norm ((summable_exp_quad_lin hτ v.im).congr fun n ↦ ?_)
    have hre : (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v).re =
        -(π * τ.im) * ((n : ℝ) ^ 2) + (-(π * τ.im + 2 * π * v.im)) * (n : ℝ) := by simp [sq]; ring
    simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp, hre]
  rw [appellLerchMu_def, appellLerchMu_def, jacobiThetaZwegers_add_tau]
  have hsplit : (∑' n : ℤ, (-1 : ℂ) ^ n *
      Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * (v + τ)) /
      (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * u))) =
      Complex.exp (-2 * π * I * u) * (∑' n : ℤ, appellMuTerm u v τ n) -
        Complex.exp (-2 * π * I * u) *
          (∑' n : ℤ, (-1 : ℂ) ^ n *
            Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v)) := by
    rw [sub_eq_add_neg, ← tsum_mul_left, ← neg_mul, ← tsum_mul_left,
      ← (hs1.mul_left _).tsum_add (hs_jac.mul_left _)]
    refine tsum_congr fun n ↦ ?_
    dsimp only [appellMuTerm]
    have h1_ne := one_sub_exp_lin_ne_zero hu n
    have hnum : Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * (v + τ)) =
        Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) *
          Complex.exp (2 * π * I * n * τ) := by rw [← Complex.exp_add]; congr 1; ring
    have hden_split : Complex.exp (2 * π * I * n * τ) =
        Complex.exp (-2 * π * I * u) -
          Complex.exp (-2 * π * I * u) *
            (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * u)) := by
      have hprod : Complex.exp (-2 * π * I * u) *
          Complex.exp (2 * π * I * n * τ + 2 * π * I * u) = Complex.exp (2 * π * I * n * τ) := by
        rw [← Complex.exp_add]; congr 1; ring
      linear_combination -hprod
    rw [hnum]
    apply mul_right_cancel₀ h1_ne
    rw [div_mul_cancel₀ _ h1_ne, add_mul, mul_assoc (Complex.exp (-2 * π * I * u)),
      div_mul_cancel₀ _ h1_ne]
    linear_combination (-1 : ℂ) ^ n *
      Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) * hden_split
  rw [hsplit, tsum_jacobi_sum_eq_jacobiThetaZwegers]
  change Complex.exp (π * I * u) /
      (-Complex.exp (-π * I * τ - 2 * π * I * v) * jacobiThetaZwegers v τ) * _ =
    -Complex.exp (π * I * τ - 2 * π * I * (u - v)) *
      (Complex.exp (π * I * u) / jacobiThetaZwegers v τ * ∑' n : ℤ, appellMuTerm u v τ n) -
      I * Complex.exp (3 * π * I * τ / 4 - π * I * (u - v))
  have hexp_den : -Complex.exp (-π * I * τ - 2 * π * I * v) ≠ 0 :=
    neg_ne_zero.mpr (Complex.exp_ne_zero _)
  have hexp1 : Complex.exp (π * I * u) * Complex.exp (-2 * π * I * u) =
      (-Complex.exp (-π * I * τ - 2 * π * I * v)) *
        (-Complex.exp (π * I * τ - 2 * π * I * (u - v)) * Complex.exp (π * I * u)) := by
    rw [← mul_assoc, neg_mul_neg, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  have hexp2 : Complex.exp (π * I * u) *
      (Complex.exp (-2 * π * I * u) * (-I * Complex.exp (-π * I * v - π * I * τ / 4))) =
      (-Complex.exp (-π * I * τ - 2 * π * I * v)) *
        (I * Complex.exp (3 * π * I * τ / 4 - π * I * (u - v))) := by
    calc Complex.exp (π * I * u) *
          (Complex.exp (-2 * π * I * u) * (-I * Complex.exp (-π * I * v - π * I * τ / 4)))
        = -I * (Complex.exp (π * I * u) * Complex.exp (-2 * π * I * u) *
            Complex.exp (-π * I * v - π * I * τ / 4)) := by ring
      _ = -I * Complex.exp (-π * I * u - π * I * v - π * I * τ / 4) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 2; ring
      _ = (-Complex.exp (-π * I * τ - 2 * π * I * v)) *
            (I * Complex.exp (3 * π * I * τ / 4 - π * I * (u - v))) := by
          rw [neg_mul I, neg_mul (Complex.exp _), mul_left_comm (Complex.exp _), ← Complex.exp_add]
          congr 3; ring
  apply mul_right_cancel₀ (mul_ne_zero hexp_den hθ_ne)
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (mul_ne_zero hexp_den hθ_ne), sub_mul]
  have hd : ∀ x : ℂ, x / jacobiThetaZwegers v τ *
      ((-Complex.exp (-π * I * τ - 2 * π * I * v)) * jacobiThetaZwegers v τ) =
      x * (-Complex.exp (-π * I * τ - 2 * π * I * v)) := fun x ↦ by
    rw [mul_comm (-Complex.exp _), ← mul_assoc, div_mul_cancel₀ _ hθ_ne]
  rw [mul_assoc (-Complex.exp (π * I * τ - 2 * π * I * (u - v))),
    div_mul_eq_mul_div, hd]
  linear_combination (∑' n : ℤ, appellMuTerm u v τ n) * hexp1 - jacobiThetaZwegers v τ * hexp2

/-! ### 2. Full Lattice Transformation Laws of $\widetilde{\mu}(u, v; \tau)$ (Prop. 2.2(a)) -/

/-- Periodicity $\widetilde{\mu}(u + 1, v; \tau) = -\widetilde{\mu}(u, v; \tau)$. -/
theorem completedMu_add_one_left (u v : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    completedMu (u + 1) v τ = -completedMu u v τ := by
  rw [completedMu_def, completedMu_def, appellLerchMu_add_one_left,
    show u + 1 - v = (u - v) + 1 by ring, zwegersR_add_one _ hτ]
  ring

/-- Periodicity $\widetilde{\mu}(u, v + 1; \tau) = -\widetilde{\mu}(u, v; \tau)$. -/
theorem completedMu_add_one_right (u v : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    completedMu u (v + 1) τ = -completedMu u v τ := by
  rw [completedMu_def, completedMu_def, appellLerchMu_add_one_right,
    show u - (v + 1) = u - v - 1 by ring]
  have hR := zwegersR_add_one (u - v - 1) hτ
  rw [show u - v - 1 + 1 = u - v by ring] at hR
  rw [hR]
  ring

/-- Quasi-periodicity $\widetilde{\mu}(u + \tau, v; \tau) =
-e^{\pi i \tau + 2\pi i (u - v)} \widetilde{\mu}(u, v; \tau)$. -/
theorem completedMu_add_tau_left {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu : ∀ m l : ℤ, u ≠ m * τ + l) (hv : ∀ m l : ℤ, v ≠ m * τ + l) :
    completedMu (u + τ) v τ =
      -Complex.exp (π * I * τ + 2 * π * I * (u - v)) * completedMu u v τ := by
  rw [completedMu_def, completedMu_def, appellLerchMu_add_tau_left hτ hu hv,
    show u + τ - v = (u - v) + τ by ring]
  have hR := zwegersR_add_tau (u - v) hτ
  have hR_eq : zwegersR ((u - v) + τ) τ =
      2 * Complex.exp (π * I * (u - v) + 3 * π * I * τ / 4) -
        Complex.exp (2 * π * I * (u - v) + π * I * τ) * zwegersR (u - v) τ := by
    have hmul := congrArg (· * Complex.exp (2 * π * I * (u - v) + π * I * τ)) hR
    have hone : Complex.exp (-2 * π * I * (u - v) - π * I * τ) *
        Complex.exp (2 * π * I * (u - v) + π * I * τ) = 1 := by
      rw [← Complex.exp_add, show -2 * π * I * (u - v) - π * I * τ +
        (2 * π * I * (u - v) + π * I * τ) = 0 by ring, Complex.exp_zero]
    have htwo : 2 * Complex.exp (-π * I * (u - v) - π * I * τ / 4) *
        Complex.exp (2 * π * I * (u - v) + π * I * τ) =
        2 * Complex.exp (π * I * (u - v) + 3 * π * I * τ / 4) := by
      rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
    have hmul' : zwegersR (u - v) τ * Complex.exp (2 * π * I * (u - v) + π * I * τ) +
        (Complex.exp (-2 * π * I * (u - v) - π * I * τ) *
          Complex.exp (2 * π * I * (u - v) + π * I * τ)) * zwegersR ((u - v) + τ) τ =
        2 * Complex.exp (-π * I * (u - v) - π * I * τ / 4) *
          Complex.exp (2 * π * I * (u - v) + π * I * τ) := by
      linear_combination hmul
    rw [hone, one_mul, htwo] at hmul'
    linear_combination hmul'
  rw [hR_eq]
  have hexp_cancel : Complex.exp (3 * π * I * τ / 4 + π * I * (u - v)) =
      Complex.exp (π * I * (u - v) + 3 * π * I * τ / 4) := by congr 1; ring
  have hexp_mul : Complex.exp (2 * π * I * (u - v) + π * I * τ) =
      Complex.exp (π * I * τ + 2 * π * I * (u - v)) := by congr 1; ring
  rw [hexp_cancel, hexp_mul]
  ring

/-- Quasi-periodicity $\widetilde{\mu}(u, v + \tau; \tau) =
-e^{\pi i \tau - 2\pi i (u - v)} \widetilde{\mu}(u, v; \tau)$. -/
theorem completedMu_add_tau_right {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu : ∀ m l : ℤ, u ≠ m * τ + l) (hv : ∀ m l : ℤ, v ≠ m * τ + l) :
    completedMu u (v + τ) τ =
      -Complex.exp (π * I * τ - 2 * π * I * (u - v)) * completedMu u v τ := by
  rw [completedMu_def, completedMu_def, appellLerchMu_add_tau_right hτ hu hv,
    show u - (v + τ) = (u - v) - τ by ring]
  have hR := zwegersR_add_tau ((u - v) - τ) hτ
  rw [show (u - v) - τ + τ = u - v by ring] at hR
  have hR_eq : zwegersR ((u - v) - τ) τ =
      2 * Complex.exp (-π * I * (u - v) + 3 * π * I * τ / 4) -
        Complex.exp (-2 * π * I * (u - v) + π * I * τ) * zwegersR (u - v) τ := by
    have hexp1 : -π * I * ((u - v) - τ) - π * I * τ / 4 = -π * I * (u - v) + 3 * π * I * τ / 4 := by
      ring
    have hexp2 : -2 * π * I * ((u - v) - τ) - π * I * τ = -2 * π * I * (u - v) + π * I * τ := by
      ring
    rw [hexp1, hexp2] at hR
    linear_combination hR
  rw [hR_eq]
  have hexp_cancel : Complex.exp (3 * π * I * τ / 4 - π * I * (u - v)) =
      Complex.exp (-π * I * (u - v) + 3 * π * I * τ / 4) := by congr 1; ring
  have hexp_mul : Complex.exp (-2 * π * I * (u - v) + π * I * τ) =
      Complex.exp (π * I * τ - 2 * π * I * (u - v)) := by congr 1; ring
  rw [hexp_cancel, hexp_mul]
  ring

private lemma completedMu_add_int_left (u v : ℂ) {τ : ℂ} (hτ : 0 < τ.im) (l : ℤ) :
    completedMu (u + l) v τ = (-1 : ℂ) ^ l * completedMu u v τ := by
  induction l using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [← add_assoc, completedMu_add_one_left _ _ hτ, ih, zpow_add₀ (by norm_num), zpow_one]; ring
  | pred k ih =>
    push_cast at ih ⊢
    have hstep := completedMu_add_one_left (u - (k : ℂ) - 1) v hτ
    rw [show u - (k : ℂ) - 1 + 1 = u - (k : ℂ) by ring] at hstep
    rw [show u + (-(k : ℂ) - 1) = u - (k : ℂ) - 1 by ring,
      show completedMu (u - (k : ℂ) - 1) v τ = -completedMu (u - (k : ℂ)) v τ by
        linear_combination hstep,
      show u - (k : ℂ) = u + -(k : ℂ) by ring, ih,
      sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one]; ring

private lemma completedMu_add_int_right (u v : ℂ) {τ : ℂ} (hτ : 0 < τ.im) (n : ℤ) :
    completedMu u (v + n) τ = (-1 : ℂ) ^ n * completedMu u v τ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [← add_assoc, completedMu_add_one_right _ _ hτ, ih, zpow_add₀ (by norm_num), zpow_one]; ring
  | pred k ih =>
    push_cast at ih ⊢
    have hstep := completedMu_add_one_right u (v - (k : ℂ) - 1) hτ
    rw [show v - (k : ℂ) - 1 + 1 = v - (k : ℂ) by ring] at hstep
    rw [show v + (-(k : ℂ) - 1) = v - (k : ℂ) - 1 by ring,
      show completedMu u (v - (k : ℂ) - 1) τ = -completedMu u (v - (k : ℂ)) τ by
        linear_combination hstep,
      show v - (k : ℂ) = v + -(k : ℂ) by ring, ih,
      sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one]; ring

private lemma completedMu_add_int_mul_tau_left {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu : ∀ m l : ℤ, u ≠ m * τ + l) (hv : ∀ m l : ℤ, v ≠ m * τ + l) (k : ℤ) :
    completedMu (u + k * τ) v τ =
      (-1 : ℂ) ^ k * Complex.exp (π * I * (k : ℂ) ^ 2 * τ + 2 * π * I * (k : ℂ) * (u - v)) *
        completedMu u v τ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ j ih =>
    push_cast at ih ⊢
    have huj : ∀ m l : ℤ, u + (j : ℂ) * τ ≠ m * τ + l := fun m l h ↦
      hu (m - j) l (by push_cast; linear_combination h)
    rw [show u + ((j : ℂ) + 1) * τ = (u + (j : ℂ) * τ) + τ by ring,
      completedMu_add_tau_left hτ huj hv, ih, zpow_add₀ (by norm_num), zpow_one]
    have hexp : Complex.exp (π * I * τ + 2 * π * I * (u + (j : ℂ) * τ - v)) *
        Complex.exp (π * I * (j : ℂ) ^ 2 * τ + 2 * π * I * (j : ℂ) * (u - v)) =
        Complex.exp (π * I * ((j : ℂ) + 1) ^ 2 * τ + 2 * π * I * ((j : ℂ) + 1) * (u - v)) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination -((-1 : ℂ) ^ (j : ℤ) * completedMu u v τ) * hexp
  | pred j ih =>
    push_cast at ih ⊢
    have huj1 : ∀ m l : ℤ, u + (-(j : ℂ) - 1) * τ ≠ m * τ + l := fun m l h ↦
      hu (m + j + 1) l (by push_cast; linear_combination h)
    have hstep := completedMu_add_tau_left hτ huj1 hv
    rw [show u + (-(j : ℂ) - 1) * τ + τ = u + -(j : ℂ) * τ by ring] at hstep
    have hinv : completedMu (u + (-(j : ℂ) - 1) * τ) v τ =
        -Complex.exp (-π * I * τ - 2 * π * I * (u + (-(j : ℂ) - 1) * τ - v)) *
          completedMu (u + -(j : ℂ) * τ) v τ := by
      have hone : Complex.exp (π * I * τ + 2 * π * I * (u + (-(j : ℂ) - 1) * τ - v)) *
          Complex.exp (-π * I * τ - 2 * π * I * (u + (-(j : ℂ) - 1) * τ - v)) = 1 := by
        rw [← Complex.exp_add, show π * I * τ + 2 * π * I * (u + (-(j : ℂ) - 1) * τ - v) +
          (-π * I * τ - 2 * π * I * (u + (-(j : ℂ) - 1) * τ - v)) = 0 by ring, Complex.exp_zero]
      linear_combination Complex.exp (-π * I * τ - 2 * π * I * (u + (-(j : ℂ) - 1) * τ - v)) *
        hstep - completedMu (u + (-(j : ℂ) - 1) * τ) v τ * hone
    rw [hinv, show u + -(j : ℂ) * τ = u + (-(j : ℂ)) * τ by ring, ih]
    have hexp : Complex.exp (-π * I * τ - 2 * π * I * (u + (-(j : ℂ) - 1) * τ - v)) *
        Complex.exp (π * I * (-(j : ℂ)) ^ 2 * τ + 2 * π * I * (-(j : ℂ)) * (u - v)) =
        Complex.exp (π * I * (-(j : ℂ) - 1) ^ 2 * τ + 2 * π * I * (-(j : ℂ) - 1) * (u - v)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hpow : (-1 : ℂ) ^ (-(j : ℤ) - 1) = -((-1 : ℂ) ^ (-(j : ℤ))) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one]; ring
    rw [hpow]; linear_combination -((-1 : ℂ) ^ (-(j : ℤ)) * completedMu u v τ) * hexp

private lemma completedMu_add_int_mul_tau_right {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu : ∀ m l : ℤ, u ≠ m * τ + l) (hv : ∀ m l : ℤ, v ≠ m * τ + l) (m : ℤ) :
    completedMu u (v + m * τ) τ =
      (-1 : ℂ) ^ m * Complex.exp (π * I * (m : ℂ) ^ 2 * τ - 2 * π * I * (m : ℂ) * (u - v)) *
        completedMu u v τ := by
  induction m using Int.induction_on with
  | zero => simp
  | succ j ih =>
    push_cast at ih ⊢
    have hvj : ∀ m' l : ℤ, v + (j : ℂ) * τ ≠ m' * τ + l := fun m' l h ↦
      hv (m' - j) l (by push_cast; linear_combination h)
    rw [show v + ((j : ℂ) + 1) * τ = (v + (j : ℂ) * τ) + τ by ring,
      completedMu_add_tau_right hτ hu hvj, ih, zpow_add₀ (by norm_num), zpow_one]
    have hexp : Complex.exp (π * I * τ - 2 * π * I * (u - (v + (j : ℂ) * τ))) *
        Complex.exp (π * I * (j : ℂ) ^ 2 * τ - 2 * π * I * (j : ℂ) * (u - v)) =
        Complex.exp (π * I * ((j : ℂ) + 1) ^ 2 * τ - 2 * π * I * ((j : ℂ) + 1) * (u - v)) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination -((-1 : ℂ) ^ (j : ℤ) * completedMu u v τ) * hexp
  | pred j ih =>
    push_cast at ih ⊢
    have hvj1 : ∀ m' l : ℤ, v + (-(j : ℂ) - 1) * τ ≠ m' * τ + l := fun m' l h ↦
      hv (m' + j + 1) l (by push_cast; linear_combination h)
    have hstep := completedMu_add_tau_right hτ hu hvj1
    rw [show v + (-(j : ℂ) - 1) * τ + τ = v + -(j : ℂ) * τ by ring] at hstep
    have hinv : completedMu u (v + (-(j : ℂ) - 1) * τ) τ =
        -Complex.exp (-π * I * τ + 2 * π * I * (u - (v + (-(j : ℂ) - 1) * τ))) *
          completedMu u (v + -(j : ℂ) * τ) τ := by
      have hone : Complex.exp (π * I * τ - 2 * π * I * (u - (v + (-(j : ℂ) - 1) * τ))) *
          Complex.exp (-π * I * τ + 2 * π * I * (u - (v + (-(j : ℂ) - 1) * τ))) = 1 := by
        rw [← Complex.exp_add, show π * I * τ - 2 * π * I * (u - (v + (-(j : ℂ) - 1) * τ)) +
          (-π * I * τ + 2 * π * I * (u - (v + (-(j : ℂ) - 1) * τ))) = 0 by ring, Complex.exp_zero]
      linear_combination Complex.exp (-π * I * τ + 2 * π * I * (u - (v + (-(j : ℂ) - 1) * τ))) *
        hstep - completedMu u (v + (-(j : ℂ) - 1) * τ) τ * hone
    rw [hinv, show v + -(j : ℂ) * τ = v + (-(j : ℂ)) * τ by ring, ih]
    have hexp : Complex.exp (-π * I * τ + 2 * π * I * (u - (v + (-(j : ℂ) - 1) * τ))) *
        Complex.exp (π * I * (-(j : ℂ)) ^ 2 * τ - 2 * π * I * (-(j : ℂ)) * (u - v)) =
        Complex.exp (π * I * (-(j : ℂ) - 1) ^ 2 * τ - 2 * π * I * (-(j : ℂ) - 1) * (u - v)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hpow : (-1 : ℂ) ^ (-(j : ℤ) - 1) = -((-1 : ℂ) ^ (-(j : ℤ))) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one]; ring
    rw [hpow]; linear_combination -((-1 : ℂ) ^ (-(j : ℤ)) * completedMu u v τ) * hexp

/-- Proposition 2.2(a) (`propo:mutwidprops`): full lattice transformation law
$\widetilde{\mu}(u + k\tau + l, v + m\tau + n; \tau) =
(-1)^{k+l+m+n} e^{\pi i (k - m)^2 \tau + 2\pi i (k - m)(u - v)} \widetilde{\mu}(u, v; \tau)$. -/
theorem completedMu_add_lattice {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu : ∀ m' l' : ℤ, u ≠ m' * τ + l') (hv : ∀ m' l' : ℤ, v ≠ m' * τ + l')
    (k l m n : ℤ) :
    completedMu (u + k * τ + l) (v + m * τ + n) τ =
      (-1 : ℂ) ^ (k + l + m + n) *
        Complex.exp (π * I * ((k : ℂ) - m) ^ 2 * τ + 2 * π * I * ((k : ℂ) - m) * (u - v)) *
        completedMu u v τ := by
  have hvm : ∀ m' l' : ℤ, v + m * τ ≠ m' * τ + l' := fun m' l' h ↦
    hv (m' - m) l' (by push_cast; linear_combination h)
  rw [completedMu_add_int_left _ _ hτ, completedMu_add_int_right _ _ hτ,
    completedMu_add_int_mul_tau_left hτ hu hvm k,
    completedMu_add_int_mul_tau_right hτ hu hv m]
  have hpow : (-1 : ℂ) ^ (k + l + m + n) =
      (-1 : ℂ) ^ l * ((-1 : ℂ) ^ n * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ m)) := by
    rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
    ring
  have hexp : (π * I * (k : ℂ) ^ 2 * τ + 2 * π * I * (k : ℂ) * (u - (v + m * τ))) +
      (π * I * (m : ℂ) ^ 2 * τ - 2 * π * I * (m : ℂ) * (u - v)) =
      π * I * ((k : ℂ) - m) ^ 2 * τ + 2 * π * I * ((k : ℂ) - m) * (u - v) := by ring
  calc (-1 : ℂ) ^ l * ((-1 : ℂ) ^ n *
        ((-1 : ℂ) ^ k *
          Complex.exp (π * I * (k : ℂ) ^ 2 * τ + 2 * π * I * (k : ℂ) * (u - (v + m * τ))) *
          ((-1 : ℂ) ^ m * Complex.exp (π * I * (m : ℂ) ^ 2 * τ - 2 * π * I * (m : ℂ) * (u - v)) *
            completedMu u v τ)))
      = ((-1 : ℂ) ^ l * ((-1 : ℂ) ^ n * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ m))) *
          (Complex.exp (π * I * (k : ℂ) ^ 2 * τ + 2 * π * I * (k : ℂ) * (u - (v + m * τ))) *
            Complex.exp (π * I * (m : ℂ) ^ 2 * τ - 2 * π * I * (m : ℂ) * (u - v))) *
          completedMu u v τ := by ring
    _ = _ := by rw [← Complex.exp_add, hexp, hpow]

/-! ### 3. Inversion Symmetry and $T$-Transformation (`propo:mutwidprops` (b), (c)) -/

/-- Inversion symmetry $\mu(-u, -v; \tau) = \mu(u, v; \tau)$. -/
theorem appellLerchMu_neg (u v τ : ℂ) :
    appellLerchMu (-u) (-v) τ = appellLerchMu u v τ := by
  rw [appellLerchMu_def, appellLerchMu_def, jacobiThetaZwegers_neg,
    ← (Equiv.neg ℤ).tsum_eq]
  simp only [Equiv.neg_apply]
  have hterm : ∀ n : ℤ,
      (-1 : ℂ) ^ (-n : ℤ) *
        Complex.exp (π * I * (((-n : ℤ) : ℂ) ^ 2 + (-n : ℤ)) * τ + 2 * π * I * (-n : ℤ) * (-v)) /
        (1 - Complex.exp (2 * π * I * (-n : ℤ) * τ + 2 * π * I * (-u))) =
      -Complex.exp (2 * π * I * u) *
        ((-1 : ℂ) ^ n * Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) /
          (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * u))) := by
    intro n
    have hsign : (-1 : ℂ) ^ (-n : ℤ) = (-1 : ℂ) ^ n := by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
    have hnum : Complex.exp (π * I * (((-n : ℤ) : ℂ) ^ 2 + (-n : ℤ)) * τ +
        2 * π * I * (-n : ℤ) * (-v)) =
        Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) *
          Complex.exp (-2 * π * I * n * τ) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hden_eq : 1 - Complex.exp (2 * π * I * (-n : ℤ) * τ + 2 * π * I * (-u)) =
        -Complex.exp (-2 * π * I * n * τ - 2 * π * I * u) *
          (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * u)) := by
      have hprod : Complex.exp (-2 * π * I * n * τ - 2 * π * I * u) *
          Complex.exp (2 * π * I * n * τ + 2 * π * I * u) = 1 := by
        rw [← Complex.exp_add,
          show -2 * π * I * n * τ - 2 * π * I * u + (2 * π * I * n * τ + 2 * π * I * u) = 0 by
            ring, Complex.exp_zero]
      have hexp : 2 * π * I * ((-n : ℤ) : ℂ) * τ + 2 * π * I * (-u) =
          -2 * π * I * n * τ - 2 * π * I * u := by push_cast; ring
      rw [hexp]; linear_combination -hprod
    rw [hsign, hnum, hden_eq]
    by_cases hden0 : 1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * u) = 0
    · simp [hden0]
    · have hexp_ne : -Complex.exp (-2 * π * I * n * τ - 2 * π * I * u) ≠ 0 :=
        neg_ne_zero.mpr (Complex.exp_ne_zero _)
      have hexp_mul : Complex.exp (-2 * π * I * n * τ) =
          Complex.exp (2 * π * I * u) * Complex.exp (-2 * π * I * n * τ - 2 * π * I * u) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp_mul]
      apply mul_right_cancel₀ (mul_ne_zero hexp_ne hden0)
      rw [div_mul_cancel₀ _ (mul_ne_zero hexp_ne hden0)]
      have hd := div_mul_cancel₀ ((-1 : ℂ) ^ n *
        Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v)) hden0
      linear_combination -(-Complex.exp (2 * π * I * u) *
        (-Complex.exp (-2 * π * I * n * τ - 2 * π * I * u)) * hd)
  simp_rw [hterm]
  rw [tsum_mul_left, div_neg]
  have hpre : Complex.exp (π * I * (-u)) * (-Complex.exp (2 * π * I * u)) =
      -Complex.exp (π * I * u) := by rw [mul_neg, ← Complex.exp_add]; congr 2; ring
  linear_combination -(∑' n : ℤ, (-1 : ℂ) ^ n *
    Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) /
    (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * u))) / jacobiThetaZwegers v τ * hpre

/-- Proposition 2.2(c) (`propo:mutwidprops`, first equality):
$\widetilde{\mu}(-u, -v; \tau) = \widetilde{\mu}(u, v; \tau)$. -/
theorem completedMu_neg (u v : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    completedMu (-u) (-v) τ = completedMu u v τ := by
  rw [completedMu_def, completedMu_def, appellLerchMu_neg,
    show -u - -v = -(u - v) by ring, zwegersR_neg _ hτ]

private lemma exp_pi_I_mul_sq_add_self (n : ℤ) :
    Complex.exp (π * I * ((n : ℂ) ^ 2 + n)) = 1 := by
  obtain ⟨k, hk⟩ := (Int.even_mul_succ_self n).two_dvd
  have hk' : (n : ℂ) ^ 2 + (n : ℂ) = (k : ℂ) * 2 := by
    exact_mod_cast (by linarith : n ^ 2 + n = k * 2)
  rw [hk', show π * I * ((k : ℂ) * 2) = (k : ℂ) * (2 * π * I) by ring, exp_int_mul_two_pi_I]

private lemma jacobiThetaZwegers_add_one_tau (z τ : ℂ) :
    jacobiThetaZwegers z (τ + 1) = Complex.exp (π * I / 4) * jacobiThetaZwegers z τ := by
  rw [jacobiThetaZwegers_def, jacobiThetaZwegers_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hexp : π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ + 1) +
      2 * π * I * ((n : ℂ) + 1 / 2) * (z + 1 / 2) =
      (π * I / 4) + (π * I * ((n : ℂ) ^ 2 + n)) +
        (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ + 2 * π * I * ((n : ℂ) + 1 / 2) * (z + 1 / 2)) := by
    ring
  rw [hexp, Complex.exp_add, Complex.exp_add, exp_pi_I_mul_sq_add_self, mul_one]

/-- $T$-transformation of the Appell–Lerch series:
$\mu(u, v; \tau + 1) = e^{-\pi i / 4} \mu(u, v; \tau)$. -/
theorem appellLerchMu_add_one_tau (u v τ : ℂ) :
    appellLerchMu u v (τ + 1) = Complex.exp (-π * I / 4) * appellLerchMu u v τ := by
  rw [appellLerchMu_def, appellLerchMu_def, jacobiThetaZwegers_add_one_tau]
  have hsum : (∑' n : ℤ, (-1 : ℂ) ^ n *
      Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * (τ + 1) + 2 * π * I * n * v) /
      (1 - Complex.exp (2 * π * I * n * (τ + 1) + 2 * π * I * u))) =
      ∑' n : ℤ, (-1 : ℂ) ^ n *
        Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) /
        (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * u)) :=
    tsum_congr fun n ↦ by
      rw [show π * I * ((n : ℂ) ^ 2 + n) * (τ + 1) + 2 * π * I * n * v =
          (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) + π * I * ((n : ℂ) ^ 2 + n) by ring,
        Complex.exp_add (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v),
        exp_pi_I_mul_sq_add_self, mul_one,
        show 2 * π * I * n * (τ + 1) + 2 * π * I * u =
          (2 * π * I * n * τ + 2 * π * I * u) + (n : ℂ) * (2 * π * I) by ring,
        Complex.exp_add (2 * π * I * n * τ + 2 * π * I * u), exp_int_mul_two_pi_I, mul_one]
  rw [hsum, div_mul_eq_div_div, div_eq_mul_inv (Complex.exp (π * I * u)) (Complex.exp (π * I / 4)),
    show (Complex.exp (π * I / 4))⁻¹ = Complex.exp (-π * I / 4) by
      rw [← Complex.exp_neg]; congr 1; ring]; ring

/-- Proposition 2.2(b) (`propo:mutwidprops`, $T$-transformation):
$\widetilde{\mu}(u, v; \tau + 1) = e^{-\pi i / 4} \widetilde{\mu}(u, v; \tau)$. -/
theorem completedMu_add_one_tau (u v τ : ℂ) :
    completedMu u v (τ + 1) = Complex.exp (-π * I / 4) * completedMu u v τ := by
  rw [completedMu_def, completedMu_def, appellLerchMu_add_one_tau]
  have hR : zwegersR (u - v) (τ + 1) = Complex.exp (-π * I / 4) * zwegersR (u - v) τ := by
    rw [zwegersR_def, zwegersR_def, show (τ + 1).im = τ.im by simp, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hpar : Complex.exp (-π * I * ((m : ℂ) ^ 2 + m)) = 1 := by
      rw [show -π * I * ((m : ℂ) ^ 2 + m) = -(π * I * ((m : ℂ) ^ 2 + m)) by ring,
        Complex.exp_neg, exp_pi_I_mul_sq_add_self, inv_one]
    have hexp : -π * I * ((m : ℂ) + 1 / 2) ^ 2 * (τ + 1) -
        2 * π * I * ((m : ℂ) + 1 / 2) * (u - v) =
        (-π * I / 4) + (-π * I * ((m : ℂ) ^ 2 + m)) +
          (-π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ - 2 * π * I * ((m : ℂ) + 1 / 2) * (u - v)) := by
      ring
    rw [hexp, Complex.exp_add, Complex.exp_add, hpar, mul_one]; ring
  rw [hR]; ring

/-! ### 4. Swap Symmetry $\widetilde{\mu}(v, u; \tau) = \widetilde{\mu}(u, v; \tau)$ -/

private lemma tsum_inv_one_sub_eq_signed_geom {w : ℂ} (hw_ne : w ≠ 1) (hw0 : w ≠ 0)
    (hw_norm : ‖w‖ ≠ 1) :
    (1 - w)⁻¹ = if ‖w‖ < 1 then ∑' k : ℕ, w ^ k else -∑' k : ℕ, w ^ (-(k : ℤ) - 1) := by
  split_ifs with hlt
  · exact (tsum_geometric_of_norm_lt_one hlt).symm
  · have hgt : 1 < ‖w‖ := lt_of_le_of_ne (not_lt.mp hlt) hw_norm.symm
    have hinv : ‖w⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt
    have hrew : (∑' k : ℕ, w ^ (-(k : ℤ) - 1)) = w⁻¹ * ∑' k : ℕ, (w⁻¹) ^ k := by
      rw [← tsum_mul_left]
      exact tsum_congr fun k ↦ by
        rw [sub_eq_add_neg, zpow_add₀ hw0, zpow_neg_one, zpow_neg, zpow_natCast, inv_pow, mul_comm]
    rw [hrew, tsum_geometric_of_norm_lt_one hinv]
    have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw_ne.symm
    have h1wi : 1 - w⁻¹ ≠ 0 := fun h0 ↦ hw_ne (inv_eq_one.mp (by linear_combination -h0))
    apply mul_right_cancel₀ h1w; rw [inv_mul_cancel₀ h1w]
    apply mul_right_cancel₀ h1wi
    calc (1 : ℂ) * (1 - w⁻¹) = -w⁻¹ * (1 - w) := by field_simp [hw0]; ring
      _ = -(w⁻¹ * ((1 - w⁻¹)⁻¹ * (1 - w⁻¹))) * (1 - w) := by rw [inv_mul_cancel₀ h1wi, mul_one]
      _ = -(w⁻¹ * (1 - w⁻¹)⁻¹) * (1 - w) * (1 - w⁻¹) := by ring

private lemma not_mem_lattice_of_strip {u τ : ℂ} (hτ : 0 < τ.im)
    (hu_lo : 0 < u.im) (hu_hi : u.im < τ.im) : ∀ m l : ℤ, u ≠ m * τ + l := by
  intro m l h
  have him : u.im = (m : ℝ) * τ.im := by have := congrArg Complex.im h; simpa using this
  rcases le_or_gt m 0 with hm | hm
  · have hm0 : (m : ℝ) ≤ 0 := by exact_mod_cast hm
    nlinarith
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith

private lemma summable_triple_weighted {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu_lo : 0 < u.im) (hu_hi : u.im < τ.im) :
    Summable fun p : (ℤ × ℤ) × ℕ ↦
      let n : ℤ := p.1.1
      let m : ℤ := p.1.2
      let k : ℕ := p.2
      let s : ℂ := if 0 ≤ n then 1 else -1
      let r : ℤ := if 0 ≤ n then (k : ℤ) else -(k : ℤ) - 1
      s * (-1 : ℂ) ^ (n + m) *
        Complex.exp (π * I * ((n : ℂ) ^ 2 + n + (m : ℂ) ^ 2 + m) * τ +
          2 * π * I * ((n : ℂ) * v + ((m : ℂ) + 1) * u + (r : ℂ) * ((n : ℂ) * τ + u))) := by
  let a : ℝ := 2 * π * u.im
  let b : ℝ := 2 * π * (τ.im - u.im)
  have hcm : 0 < min a b := lt_min (mul_pos (mul_pos two_pos Real.pi_pos) hu_lo)
    (mul_pos (mul_pos two_pos Real.pi_pos) (sub_pos.mpr hu_hi))
  have hsum_k : Summable fun k : ℕ ↦ Real.exp (-min a b * (k : ℝ)) := by
    refine (summable_geometric_of_lt_one (Real.exp_pos (-min a b)).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hcm))).congr fun k ↦ ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hsum_nm := (summable_exp_quad_lin hτ v.im).mul_of_nonneg (summable_exp_quad_lin hτ u.im)
    (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  have hsum_all := hsum_nm.mul_of_nonneg hsum_k
    (fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  refine Summable.of_norm ((hsum_all.mul_left (Real.exp (2 * π * (τ.im - u.im)))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun ⟨⟨n, m⟩, k⟩ ↦ ?_)
  dsimp only
  have hs_norm : ‖if 0 ≤ n then (1 : ℂ) else -1‖ = 1 := by split_ifs <;> norm_num
  rw [norm_mul, norm_mul, hs_norm, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, one_mul,
    Complex.norm_exp, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hre : (π * I * ((n : ℂ) ^ 2 + n + (m : ℂ) ^ 2 + m) * τ +
      2 * π * I * ((n : ℂ) * v + ((m : ℂ) + 1) * u +
        ((if 0 ≤ n then (k : ℤ) else -(k : ℤ) - 1 : ℤ) : ℂ) * ((n : ℂ) * τ + u))).re =
      (-(π * τ.im) * (n : ℝ) ^ 2 + (-(π * τ.im + 2 * π * v.im)) * (n : ℝ)) +
      (-(π * τ.im) * (m : ℝ) ^ 2 + (-(π * τ.im + 2 * π * u.im)) * (m : ℝ)) -
      2 * π * u.im -
      2 * π * ((if 0 ≤ n then (k : ℤ) else -(k : ℤ) - 1 : ℤ) : ℝ) * ((n : ℝ) * τ.im + u.im) := by
    split_ifs <;> (push_cast; simp [sq]; ring)
  rw [hre]
  have htail : -2 * π * ((if 0 ≤ n then (k : ℤ) else -(k : ℤ) - 1 : ℤ) : ℝ) *
      ((n : ℝ) * τ.im + u.im) ≤ 2 * π * τ.im + -min a b * (k : ℝ) := by
    split_ifs with hn
    · have hn0 : (0 : ℝ) ≤ n := by exact_mod_cast hn
      have hlo : u.im ≤ (n : ℝ) * τ.im + u.im := by nlinarith
      have hbd : min a b ≤ 2 * π * ((n : ℝ) * τ.im + u.im) :=
        (min_le_left a b).trans (by dsimp only [a]; nlinarith [Real.pi_pos])
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast; nlinarith [Real.pi_pos]
    · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.mp hn)
      have hhi : (n : ℝ) * τ.im + u.im ≤ -(τ.im - u.im) := by nlinarith
      have hbd : min a b ≤ -2 * π * ((n : ℝ) * τ.im + u.im) :=
        (min_le_right a b).trans (by dsimp only [b]; nlinarith [Real.pi_pos])
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast; nlinarith [Real.pi_pos]
  linarith

private lemma tsum_jacobi_mul_appell_eq_triple {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu_lo : 0 < u.im) (hu_hi : u.im < τ.im) :
    (∑' m : ℤ, (-1 : ℂ) ^ m *
        Complex.exp (π * I * ((m : ℂ) ^ 2 + m) * τ + 2 * π * I * ((m : ℂ) + 1) * u)) *
      (∑' n : ℤ, (-1 : ℂ) ^ n *
        Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) /
        (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * u))) =
      ∑' p : (ℤ × ℤ) × ℕ,
        let n : ℤ := p.1.1
        let m : ℤ := p.1.2
        let k : ℕ := p.2
        let s : ℂ := if 0 ≤ n then 1 else -1
        let r : ℤ := if 0 ≤ n then (k : ℤ) else -(k : ℤ) - 1
        s * (-1 : ℂ) ^ (n + m) *
          Complex.exp (π * I * ((n : ℂ) ^ 2 + n + (m : ℂ) ^ 2 + m) * τ +
            2 * π * I * ((n : ℂ) * v + ((m : ℂ) + 1) * u + (r : ℂ) * ((n : ℂ) * τ + u))) := by
  have hu := not_mem_lattice_of_strip hτ hu_lo hu_hi
  have hsum_m : Summable fun m : ℤ ↦
      ‖(-1 : ℂ) ^ m *
        Complex.exp (π * I * ((m : ℂ) ^ 2 + m) * τ + 2 * π * I * ((m : ℂ) + 1) * u)‖ := by
    refine ((summable_exp_quad_lin hτ u.im).mul_left (Real.exp (-2 * π * u.im))).congr fun m ↦ ?_
    have hre : (π * I * ((m : ℂ) ^ 2 + m) * τ + 2 * π * I * ((m : ℂ) + 1) * u).re =
        -2 * π * u.im + (-(π * τ.im) * ((m : ℝ) ^ 2) + (-(π * τ.im + 2 * π * u.im)) * (m : ℝ)) :=
      by simp [sq]; ring
    simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp, hre]
    rw [← Real.exp_add]
  have hsum_n : Summable fun n : ℤ ↦
      ‖(-1 : ℂ) ^ n *
        Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) /
        (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * u))‖ := by
    obtain ⟨δ, hδ, hlow⟩ := exists_lower_bound_one_sub_exp_lin hτ hu
    refine ((summable_exp_quad_lin hτ v.im).mul_left δ⁻¹).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hre : (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v).re =
        -(π * τ.im) * ((n : ℝ) ^ 2) + (-(π * τ.im + 2 * π * v.im)) * (n : ℝ) := by simp [sq]; ring
    rw [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp,
      hre, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hlow n)) (Real.exp_nonneg _)
  have hsum_triple := summable_triple_weighted (v := v) hτ hu_lo hu_hi
  rw [mul_comm, tsum_mul_tsum_of_summable_norm hsum_n hsum_m, hsum_triple.tsum_prod]
  refine tsum_congr fun ⟨n, m⟩ ↦ ?_
  dsimp only
  let w : ℂ := Complex.exp (2 * π * I * n * τ + 2 * π * I * u)
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hw_norm : ‖w‖ = Real.exp (-2 * π * ((n : ℝ) * τ.im + u.im)) := by
    dsimp only [w]; rw [Complex.norm_exp]; congr 1; simp; ring
  have hw_lt_iff : ‖w‖ < 1 ↔ 0 ≤ n := by
    rw [hw_norm, Real.exp_lt_one_iff]
    constructor
    · intro hneg; by_contra hlt
      have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.mp hlt)
      have hpos : 0 < (n : ℝ) * τ.im + u.im := by nlinarith [Real.pi_pos]
      nlinarith
    · intro hge
      have hn0 : (0 : ℝ) ≤ n := by exact_mod_cast hge
      have hpos : 0 < (n : ℝ) * τ.im + u.im := by nlinarith
      nlinarith [Real.pi_pos]
  have hw_norm_ne : ‖w‖ ≠ 1 := by
    rw [hw_norm, ne_eq, Real.exp_eq_one_iff]
    intro hzero
    have hsum0 : (n : ℝ) * τ.im + u.im = 0 := by nlinarith [Real.pi_pos]
    rcases le_or_gt 0 n with hn | hn
    · have hn0 : (0 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
      nlinarith
  have hw_ne : w ≠ 1 := fun hone ↦ hw_norm_ne (by rw [hone, norm_one])
  have hinv := tsum_inv_one_sub_eq_signed_geom hw_ne hw0 hw_norm_ne
  have hmul_out :
      (-1 : ℂ) ^ n * Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) / (1 - w) *
        ((-1 : ℂ) ^ m *
          Complex.exp (π * I * ((m : ℂ) ^ 2 + m) * τ + 2 * π * I * ((m : ℂ) + 1) * u)) =
      ((-1 : ℂ) ^ (n + m) *
          Complex.exp (π * I * ((n : ℂ) ^ 2 + n + (m : ℂ) ^ 2 + m) * τ +
            2 * π * I * ((n : ℂ) * v + ((m : ℂ) + 1) * u))) * (1 - w)⁻¹ := by
    rw [zpow_add₀ (by norm_num), div_eq_mul_inv]
    have hexp : Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) *
        Complex.exp (π * I * ((m : ℂ) ^ 2 + m) * τ + 2 * π * I * ((m : ℂ) + 1) * u) =
        Complex.exp (π * I * ((n : ℂ) ^ 2 + n + (m : ℂ) ^ 2 + m) * τ +
          2 * π * I * ((n : ℂ) * v + ((m : ℂ) + 1) * u)) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination (-1 : ℂ) ^ n * (-1 : ℂ) ^ m * (1 - w)⁻¹ * hexp
  rw [hmul_out,
    show (1 - w)⁻¹ = if 0 ≤ n then ∑' k : ℕ, w ^ k else -∑' k : ℕ, w ^ (-(k : ℤ) - 1) by
      simpa only [hw_lt_iff] using hinv]
  split_ifs with hn
  · rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hwk : w ^ k = Complex.exp (2 * π * I * ((k : ℂ) * ((n : ℂ) * τ + u))) := by
      dsimp only [w]; rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [hwk, one_mul, mul_assoc ((-1 : ℂ) ^ (n + m)), ← Complex.exp_add]
    congr 2; push_cast; ring
  · rw [mul_neg, ← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    have hwk : w ^ (-(k : ℤ) - 1) =
        Complex.exp (2 * π * I * (((-(k : ℤ) - 1 : ℤ) : ℂ) * ((n : ℂ) * τ + u))) := by
      dsimp only [w]; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
    rw [hwk, neg_one_mul, ← neg_mul, ← neg_mul, mul_assoc (-((-1 : ℂ) ^ (n + m))),
      ← Complex.exp_add]
    congr 2; ring

private lemma tsum_triple_eq_double_signed {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu_lo : 0 < u.im) (hu_hi : u.im < τ.im) (hv_lo : 0 < v.im) (hv_hi : v.im < τ.im) :
    (∑' p : (ℤ × ℤ) × ℕ,
      let n : ℤ := p.1.1
      let m : ℤ := p.1.2
      let k : ℕ := p.2
      let s : ℂ := if 0 ≤ n then 1 else -1
      let r : ℤ := if 0 ≤ n then (k : ℤ) else -(k : ℤ) - 1
      s * (-1 : ℂ) ^ (n + m) *
        Complex.exp (π * I * ((n : ℂ) ^ 2 + n + (m : ℂ) ^ 2 + m) * τ +
          2 * π * I * ((n : ℂ) * v + ((m : ℂ) + 1) * u + (r : ℂ) * ((n : ℂ) * τ + u)))) =
    (∑' p : (ℤ × ℤ) × ℕ,
      let n : ℤ := p.1.1
      let m : ℤ := p.1.2
      let k : ℕ := p.2
      let s : ℂ := if 0 ≤ n then 1 else -1
      let r : ℤ := if 0 ≤ n then (k : ℤ) else -(k : ℤ) - 1
      s * (-1 : ℂ) ^ (n + m) *
        Complex.exp (π * I * ((n : ℂ) ^ 2 + n + (m : ℂ) ^ 2 + m) * τ +
          2 * π * I * ((n : ℂ) * u + ((m : ℂ) + 1) * v + (r : ℂ) * ((n : ℂ) * τ + v)))) := by
  let F : ℂ → ℂ → (ℤ × ℤ) × ℕ → ℂ := fun x y q ↦
    let n : ℤ := q.1.1
    let m : ℤ := q.1.2
    let k : ℕ := q.2
    let s : ℂ := if 0 ≤ n then 1 else -1
    let r : ℤ := if 0 ≤ n then (k : ℤ) else -(k : ℤ) - 1
    s * (-1 : ℂ) ^ (n + m) *
      Complex.exp (π * I * ((n : ℂ) ^ 2 + n + (m : ℂ) ^ 2 + m) * τ +
        2 * π * I * ((n : ℂ) * y + ((m : ℂ) + 1) * x + (r : ℂ) * ((n : ℂ) * τ + x)))
  let g : ℤ → ℂ := fun r ↦ (-1 : ℂ) ^ r * Complex.exp (π * I * ((r : ℂ) ^ 2 - r) * τ)
  have hreidx : ∀ x y : ℂ, 0 < x.im → x.im < τ.im →
      ∑' q : (ℤ × ℤ) × ℕ, F x y q =
      ∑' np : ℤ × ℤ,
        Complex.exp (2 * π * I * ((np.1 : ℂ) * (np.2 : ℂ) * τ +
            (np.1 : ℂ) * y + (np.2 : ℂ) * x)) *
          (if 0 ≤ np.1 then ∑' k : ℕ, g (np.1 - np.2 + 1 + (k : ℤ))
           else -∑' k : ℕ, g (np.1 - np.2 - (k : ℤ))) := by
    intro x y hx_lo hx_hi
    let e : (ℤ × ℤ) × ℕ ≃ (ℤ × ℤ) × ℕ :=
      { toFun := fun ⟨⟨n, m⟩, k⟩ ↦
          ⟨⟨n, m + 1 + (if 0 ≤ n then (k : ℤ) else -(k : ℤ) - 1)⟩, k⟩
        invFun := fun ⟨⟨n, p⟩, k⟩ ↦
          ⟨⟨n, p - 1 - (if 0 ≤ n then (k : ℤ) else -(k : ℤ) - 1)⟩, k⟩
        left_inv := fun ⟨⟨n, m⟩, k⟩ ↦ by ext <;> dsimp only; ring
        right_inv := fun ⟨⟨n, p⟩, k⟩ ↦ by ext <;> dsimp only; ring }
    have hsumF : Summable (F x y) := summable_triple_weighted (v := y) hτ hx_lo hx_hi
    rw [← e.symm.tsum_eq]
    have hprod := (hsumF.comp_injective e.symm.injective).tsum_prod
    change ∑' c : (ℤ × ℤ) × ℕ, (F x y ∘ e.symm) c = _
    rw [hprod]
    refine tsum_congr fun ⟨n, p⟩ ↦ ?_
    dsimp only [Function.comp_apply, F, e, Equiv.coe_fn_symm_mk]
    split_ifs with hn
    · rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      dsimp only [g]
      have hsign : (-1 : ℂ) ^ (n + (p - 1 - (k : ℤ))) = (-1 : ℂ) ^ (n - p + 1 + (k : ℤ)) := by
        rw [show n + (p - 1 - (k : ℤ)) = (n - p + 1 + (k : ℤ)) + 2 * (p - 1 - (k : ℤ)) by ring,
          zpow_add₀ (by norm_num), zpow_mul]; norm_num
      have hexp : π * I * ((n : ℂ) ^ 2 + n + ((p - 1 - (k : ℤ) : ℤ) : ℂ) ^ 2 +
            (p - 1 - (k : ℤ) : ℤ)) * τ +
          2 * π * I * ((n : ℂ) * y + (((p - 1 - (k : ℤ) : ℤ) : ℂ) + 1) * x +
            (((k : ℤ) : ℂ)) * ((n : ℂ) * τ + x)) =
          2 * π * I * ((n : ℂ) * p * τ + (n : ℂ) * y + (p : ℂ) * x) +
            π * I * (((n - p + 1 + (k : ℤ) : ℤ) : ℂ) ^ 2 - (n - p + 1 + (k : ℤ) : ℤ)) * τ := by
        push_cast; ring
      rw [one_mul, hsign, hexp, Complex.exp_add]; ring
    · rw [mul_neg, ← tsum_mul_left, ← tsum_neg]
      refine tsum_congr fun k ↦ ?_
      dsimp only [g]
      have hsign : (-1 : ℂ) ^ (n + (p - 1 - (-(k : ℤ) - 1))) = (-1 : ℂ) ^ (n - p - (k : ℤ)) := by
        rw [show n + (p - 1 - (-(k : ℤ) - 1)) = (n - p - (k : ℤ)) + 2 * (p + (k : ℤ)) by ring,
          zpow_add₀ (by norm_num), zpow_mul]; norm_num
      have hexp : π * I * ((n : ℂ) ^ 2 + n + ((p - 1 - (-(k : ℤ) - 1) : ℤ) : ℂ) ^ 2 +
            (p - 1 - (-(k : ℤ) - 1) : ℤ)) * τ +
          2 * π * I * ((n : ℂ) * y + (((p - 1 - (-(k : ℤ) - 1) : ℤ) : ℂ) + 1) * x +
            ((-(k : ℤ) - 1 : ℤ) : ℂ) * ((n : ℂ) * τ + x)) =
          2 * π * I * ((n : ℂ) * p * τ + (n : ℂ) * y + (p : ℂ) * x) +
            π * I * (((n - p - (k : ℤ) : ℤ) : ℂ) ^ 2 - (n - p - (k : ℤ) : ℤ)) * τ := by
        push_cast; ring
      rw [neg_one_mul, hsign, hexp, Complex.exp_add]; ring
  have hg_odd : ∀ r : ℤ, g (-r + 1) = -g r := fun r ↦ by
    dsimp only [g]
    have hpow : (-1 : ℂ) ^ (-r + 1 : ℤ) = -((-1 : ℂ) ^ r) := by
      rw [zpow_add₀ (by norm_num), zpow_one, zpow_neg, ← inv_zpow, inv_neg, inv_one]; ring
    have hexp : (((-r + 1 : ℤ) : ℂ) ^ 2 - (-r + 1 : ℤ)) = (r : ℂ) ^ 2 - r := by push_cast; ring
    rw [hpow, hexp]; ring
  have htheta_zero : ∀ d : ℤ,
      (∑' k : ℕ, g (d + 1 + (k : ℤ))) + ∑' k : ℕ, g (d - (k : ℤ)) = 0 := by
    intro d
    have hg_sum : Summable g := by
      refine Summable.of_norm ((summable_exp_quad_lin hτ (-τ.im)).congr fun r ↦ ?_)
      have hre : (π * I * ((r : ℂ) ^ 2 - r) * τ).re =
          -(π * τ.im) * (r : ℝ) ^ 2 + (-(π * τ.im + 2 * π * -τ.im)) * (r : ℝ) := by simp [sq]; ring
      dsimp only [g]
      rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp, hre]
    have hsplit_int : ∑' r : ℤ, g r = (∑' k : ℕ, g (d + 1 + (k : ℤ))) +
        ∑' k : ℕ, g (d - (k : ℤ)) := by
      let eZ : ℤ ≃ Bool × ℕ :=
        { toFun := fun r ↦ if d + 1 ≤ r then (true, (r - (d + 1)).toNat)
            else (false, (d - r).toNat)
          invFun := fun ⟨b, k⟩ ↦ if b then d + 1 + (k : ℤ) else d - (k : ℤ)
          left_inv := fun r ↦ by
            by_cases h : d + 1 ≤ r
            · dsimp only; rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]; dsimp only; simp; omega
            · dsimp only; rw [ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]; dsimp only; simp; omega
          right_inv := fun ⟨b, k⟩ ↦ by
            cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]; ext <;> simp
            · rw [ite_eq_left_iff.mpr (fun h ↦ by omega)]; ext <;> simp }
      rw [← eZ.symm.tsum_eq]
      have hprod := (hg_sum.comp_injective eZ.symm.injective).tsum_prod
      change ∑' x : Bool × ℕ, (g ∘ eZ.symm) x = _
      rw [hprod, tsum_bool]
      dsimp only [Function.comp_apply, eZ, Equiv.coe_fn_symm_mk]
      simp only [Bool.false_eq_true, ↓reduceIte, add_comm]
    have hzero_int : ∑' r : ℤ, g r = 0 := by
      have hneg : ∑' r : ℤ, g (-r + 1) = -∑' r : ℤ, g r := by
        rw [← tsum_neg]; exact tsum_congr hg_odd
      have heq := ((Equiv.neg ℤ).trans (Equiv.addRight (1 : ℤ))).tsum_eq g
      simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight] at heq
      rw [heq] at hneg
      exact CharZero.eq_neg_self_iff.mp hneg
    exact hsplit_int.symm.trans hzero_int
  have htail_symm : ∀ a b : ℤ,
      (if 0 ≤ a then ∑' k : ℕ, g (a - b + 1 + (k : ℤ)) else -∑' k : ℕ, g (a - b - (k : ℤ))) =
      (if 0 ≤ b then ∑' k : ℕ, g (b - a + 1 + (k : ℤ)) else -∑' k : ℕ, g (b - a - (k : ℤ))) := by
    intro a b
    have hrefl : ∀ d : ℤ,
        (∑' k : ℕ, g (d + 1 + (k : ℤ))) = -∑' k : ℕ, g (-d - (k : ℤ)) := fun d ↦ by
      rw [← tsum_neg]
      exact tsum_congr fun k ↦ by
        rw [show d + 1 + (k : ℤ) = -(-d - (k : ℤ)) + 1 by ring, hg_odd]
    have hneg_tail : ∀ d : ℤ,
        (-∑' k : ℕ, g (d - (k : ℤ))) = ∑' k : ℕ, g (d + 1 + (k : ℤ)) := fun d ↦ by
      linear_combination -(htheta_zero d)
    have hboth : (∑' k : ℕ, g (a - b + 1 + (k : ℤ))) = ∑' k : ℕ, g (b - a + 1 + (k : ℤ)) := by
      rw [hrefl (a - b), show -(a - b) = b - a by ring, hneg_tail (b - a)]
    split_ifs
    · exact hboth
    · rw [hrefl (a - b), show -(a - b) = b - a by ring]
    · rw [hneg_tail (a - b), hboth]
    · rw [hneg_tail (a - b), hneg_tail (b - a), hboth]
  change ∑' q : (ℤ × ℤ) × ℕ, F u v q = ∑' q : (ℤ × ℤ) × ℕ, F v u q
  rw [hreidx u v hu_lo hu_hi, hreidx v u hv_lo hv_hi, ← (Equiv.prodComm ℤ ℤ).tsum_eq]
  refine tsum_congr fun ⟨n, p⟩ ↦ ?_
  dsimp only [Equiv.prodComm_apply, Prod.swap]
  congr 1
  · congr 2; ring
  · exact htail_symm p n

private lemma appellLerchMu_swap_strip {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu_lo : 0 < u.im) (hu_hi : u.im < τ.im) (hv_lo : 0 < v.im) (hv_hi : v.im < τ.im) :
    appellLerchMu v u τ = appellLerchMu u v τ := by
  have hu := not_mem_lattice_of_strip hτ hu_lo hu_hi
  have hv := not_mem_lattice_of_strip hτ hv_lo hv_hi
  have hθu : jacobiThetaZwegers u τ ≠ 0 := jacobiThetaZwegers_ne_zero hτ hu
  have hθv : jacobiThetaZwegers v τ ≠ 0 := jacobiThetaZwegers_ne_zero hτ hv
  have hsymm := tsum_triple_eq_double_signed hτ hu_lo hu_hi hv_lo hv_hi
  rw [← tsum_jacobi_mul_appell_eq_triple hτ hu_lo hu_hi,
    ← tsum_jacobi_mul_appell_eq_triple hτ hv_lo hv_hi] at hsymm
  have hmu_eq : ∀ x y : ℂ, jacobiThetaZwegers y τ ≠ 0 →
      (∑' m : ℤ, (-1 : ℂ) ^ m *
          Complex.exp (π * I * ((m : ℂ) ^ 2 + m) * τ + 2 * π * I * ((m : ℂ) + 1) * x)) *
        (∑' n : ℤ, (-1 : ℂ) ^ n *
          Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * y) /
          (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * x))) =
      -I * Complex.exp (-π * I * τ / 4) *
        (jacobiThetaZwegers x τ * jacobiThetaZwegers y τ) * appellLerchMu x y τ := by
    intro x y hθy
    have hpull : (∑' m : ℤ, (-1 : ℂ) ^ m *
        Complex.exp (π * I * ((m : ℂ) ^ 2 + m) * τ + 2 * π * I * ((m : ℂ) + 1) * x)) =
        Complex.exp (2 * π * I * x) * ∑' m : ℤ, (-1 : ℂ) ^ m *
          Complex.exp (π * I * ((m : ℂ) ^ 2 + m) * τ + 2 * π * I * m * x) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun m ↦ by
        rw [show π * I * ((m : ℂ) ^ 2 + m) * τ + 2 * π * I * ((m : ℂ) + 1) * x =
          2 * π * I * x + (π * I * ((m : ℂ) ^ 2 + m) * τ + 2 * π * I * m * x) by ring,
          Complex.exp_add]; ring
    rw [hpull, tsum_jacobi_sum_eq_jacobiThetaZwegers, appellLerchMu_def]
    have hexp : Complex.exp (2 * π * I * x) * Complex.exp (-π * I * x - π * I * τ / 4) =
        Complex.exp (-π * I * τ / 4) * Complex.exp (π * I * x) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    apply mul_right_cancel₀ hθy
    rw [mul_assoc (-I * Complex.exp (-π * I * τ / 4) *
        (jacobiThetaZwegers x τ * jacobiThetaZwegers y τ)),
      mul_right_comm (Complex.exp (π * I * x) / jacobiThetaZwegers y τ),
      div_mul_cancel₀ _ hθy]
    linear_combination -I * (jacobiThetaZwegers x τ * jacobiThetaZwegers y τ) *
      (∑' n : ℤ, (-1 : ℂ) ^ n *
        Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * y) /
        (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * x))) * hexp
  rw [hmu_eq u v hθv, hmu_eq v u hθu, mul_comm (jacobiThetaZwegers v τ) (jacobiThetaZwegers u τ)]
    at hsymm
  have hpre_ne : -I * Complex.exp (-π * I * τ / 4) *
      (jacobiThetaZwegers u τ * jacobiThetaZwegers v τ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (Complex.exp_ne_zero _))
      (mul_ne_zero hθu hθv)
  exact (mul_left_cancel₀ hpre_ne hsymm).symm

private lemma appellLerchMu_swap_of_not_int_im {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu_im : ∀ m : ℤ, u.im ≠ m * τ.im) (hv_im : ∀ m : ℤ, v.im ≠ m * τ.im) :
    appellLerchMu v u τ = appellLerchMu u v τ := by
  have hu : ∀ m l : ℤ, u ≠ m * τ + l := fun m l h ↦
    hu_im m (by have := congrArg Complex.im h; simpa using this)
  have hv : ∀ m l : ℤ, v ≠ m * τ + l := fun m l h ↦
    hv_im m (by have := congrArg Complex.im h; simpa using this)
  let k : ℤ := ⌊u.im / τ.im⌋
  let m : ℤ := ⌊v.im / τ.im⌋
  let u' : ℂ := u - k * τ
  let v' : ℂ := v - m * τ
  have hu'_lo : 0 < u'.im := by
    have hlt : (k : ℝ) < u.im / τ.im := lt_of_le_of_ne (Int.floor_le _) fun heq ↦
      hu_im k ((eq_div_iff hτ.ne').mp heq).symm
    have : (k : ℝ) * τ.im < u.im := (lt_div_iff₀ hτ).mp hlt
    simp only [u', sub_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero]; linarith
  have hu'_hi : u'.im < τ.im := by
    have : u.im < ((k : ℝ) + 1) * τ.im := (div_lt_iff₀ hτ).mp (Int.lt_floor_add_one _)
    simp only [u', sub_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero]; linarith
  have hv'_lo : 0 < v'.im := by
    have hlt : (m : ℝ) < v.im / τ.im := lt_of_le_of_ne (Int.floor_le _) fun heq ↦
      hv_im m ((eq_div_iff hτ.ne').mp heq).symm
    have : (m : ℝ) * τ.im < v.im := (lt_div_iff₀ hτ).mp hlt
    simp only [v', sub_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero]; linarith
  have hv'_hi : v'.im < τ.im := by
    have : v.im < ((m : ℝ) + 1) * τ.im := (div_lt_iff₀ hτ).mp (Int.lt_floor_add_one _)
    simp only [v', sub_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero]; linarith
  have hu' : ∀ m' l' : ℤ, u' ≠ m' * τ + l' := fun m' l' h ↦
    hu (m' + k) l' (by push_cast; dsimp only [u'] at h; linear_combination h)
  have hv' : ∀ m' l' : ℤ, v' ≠ m' * τ + l' := fun m' l' h ↦
    hv (m' + m) l' (by push_cast; dsimp only [v'] at h; linear_combination h)
  have hswap_comp : completedMu v u τ = completedMu u v τ := by
    have hswap' : completedMu v' u' τ = completedMu u' v' τ := by
      rw [completedMu_def, completedMu_def, appellLerchMu_swap_strip hτ hu'_lo hu'_hi hv'_lo hv'_hi,
        show v' - u' = -(u' - v') by ring, zwegersR_neg _ hτ]
    have hlat1 := completedMu_add_lattice hτ hu' hv' k 0 m 0
    have hlat2 := completedMu_add_lattice hτ hv' hu' m 0 k 0
    have hu_eq : u' + (k : ℂ) * τ + (0 : ℤ) = u := by dsimp only [u']; simp
    have hv_eq : v' + (m : ℂ) * τ + (0 : ℤ) = v := by dsimp only [v']; simp
    rw [hu_eq, hv_eq] at hlat1 hlat2
    rw [hlat1, hlat2, hswap']
    congr 1; congr 1
    · congr 1; omega
    · congr 1; ring
  rw [completedMu_def, completedMu_def, show v - u = -(u - v) by ring, zwegersR_neg _ hτ]
    at hswap_comp
  linear_combination hswap_comp

private lemma continuous_jacobiThetaZwegers_vertical {u τ : ℂ} (hτ : 0 < τ.im) :
    Continuous fun t : ℝ ↦ jacobiThetaZwegers (u + I * (t : ℂ)) τ := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hfn : (fun t : ℝ ↦ jacobiThetaZwegers (u + I * (t : ℂ)) τ) =
      fun t : ℝ ↦ ∑' n : ℤ, Complex.exp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
        2 * π * I * ((n : ℂ) + 1 / 2) * (u + I * (t : ℂ) + 1 / 2)) :=
    funext fun t ↦ jacobiThetaZwegers_def _ _
  rw [hfn]
  let M : ℝ := |u.im| + |t₀| + 1
  have hsum_bd : Summable fun n : ℤ ↦
      Real.exp (-(π * τ.im) * ((n : ℝ) + 1 / 2) ^ 2 + 2 * π * M * |(n : ℝ) + 1 / 2|) := by
    have hside : ∀ s : ℝ, Summable fun n : ℤ ↦
        Real.exp (-(π * τ.im) * ((n : ℝ) + 1 / 2) ^ 2 + 2 * π * s * ((n : ℝ) + 1 / 2)) := by
      intro s
      have hcomp := summable_exp_neg_mul_int_add_sq (mul_pos Real.pi_pos hτ) (1 / 2 - s / τ.im)
      have hpi_ne : π * τ.im ≠ 0 := (mul_pos Real.pi_pos hτ).ne'
      refine (hcomp.mul_left (Real.exp (π * s ^ 2 / τ.im))).congr fun n ↦ ?_
      rw [← Real.exp_add]; congr 1; field_simp [hpi_ne, hτ.ne']; ring
    refine ((hside M).add (hside (-M))).of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun n ↦ ?_
    rcases le_or_gt 0 ((n : ℝ) + 1 / 2) with hnn | hnn
    · rw [abs_of_nonneg hnn]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_neg hnn]
      have : -(π * τ.im) * ((n : ℝ) + 1 / 2) ^ 2 + 2 * π * M * -((n : ℝ) + 1 / 2) =
          -(π * τ.im) * ((n : ℝ) + 1 / 2) ^ 2 + 2 * π * (-M) * ((n : ℝ) + 1 / 2) := by ring
      rw [this]; exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hcontOn : ContinuousOn
      (fun t : ℝ ↦ ∑' n : ℤ, Complex.exp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
        2 * π * I * ((n : ℂ) + 1 / 2) * (u + I * (t : ℂ) + 1 / 2)))
      (Set.Icc (t₀ - 1) (t₀ + 1)) := by
    refine continuousOn_tsum (u := fun n : ℤ ↦
        Real.exp (-(π * τ.im) * ((n : ℝ) + 1 / 2) ^ 2 + 2 * π * M * |(n : ℝ) + 1 / 2|))
      (fun n ↦ (Complex.continuous_exp.comp (by fun_prop)).continuousOn) hsum_bd fun n t ht ↦ ?_
    rw [Complex.norm_exp, Real.exp_le_exp]
    have hre : (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ +
        2 * π * I * ((n : ℂ) + 1 / 2) * (u + I * (t : ℂ) + 1 / 2)).re =
        -(π * τ.im) * ((n : ℝ) + 1 / 2) ^ 2 - 2 * π * ((n : ℝ) + 1 / 2) * (u.im + t) := by
      simp [sq]; ring
    rw [hre]
    have ht_abs : |u.im + t| ≤ M := by
      have ht1 : |t| ≤ |t₀| + 1 := abs_le.mpr
        ⟨by linarith [ht.1, neg_le_abs t₀], by linarith [ht.2, le_abs_self t₀]⟩
      calc |u.im + t| ≤ |u.im| + |t| := abs_add_le _ _
        _ ≤ M := by dsimp only [M]; linarith
    have hprod : -(((n : ℝ) + 1 / 2) * (u.im + t)) ≤ M * |(n : ℝ) + 1 / 2| := by
      calc -(((n : ℝ) + 1 / 2) * (u.im + t)) ≤ |((n : ℝ) + 1 / 2) * (u.im + t)| := neg_le_abs _
        _ = |(n : ℝ) + 1 / 2| * |u.im + t| := abs_mul _ _
        _ ≤ |(n : ℝ) + 1 / 2| * M := mul_le_mul_of_nonneg_left ht_abs (abs_nonneg _)
        _ = M * |(n : ℝ) + 1 / 2| := mul_comm _ _
    nlinarith [Real.pi_pos]
  exact hcontOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

private lemma continuousAt_appellLerchMu_vertical_left {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu : ∀ m l : ℤ, u ≠ m * τ + l) :
    ContinuousAt (fun t : ℝ ↦ appellLerchMu (u + I * (t : ℂ)) v τ) 0 := by
  obtain ⟨δ, hδ, hlow⟩ := exists_lower_bound_one_sub_exp_lin hτ hu
  obtain ⟨ε, hε, hε_bd⟩ : ∃ ε : ℝ, 0 < ε ∧
      ∀ t : ℝ, |t| ≤ ε → |Real.exp (-2 * π * t) - 1| ≤ min (δ / 4) (1 / 4) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ Real.exp (-2 * π * t) - 1) 0 :=
      (Real.continuous_exp.comp (by fun_prop)).continuousAt.sub continuousAt_const
    obtain ⟨ε, hε, hball⟩ := (Metric.continuousAt_iff.mp hcont) (min (δ / 4) (1 / 4))
      (lt_min (by linarith) (by norm_num))
    refine ⟨ε / 2, by linarith, fun t ht ↦ ?_⟩
    have hb := hball (by rw [Real.dist_eq, sub_zero]; linarith)
    rw [Real.dist_eq] at hb
    simpa only [mul_zero, Real.exp_zero, sub_self, sub_zero] using hb.le
  let c : ℝ := min (δ / 2) (1 / 2)
  have hc : 0 < c := lt_min (by linarith) (by norm_num)
  have hden_low : ∀ n : ℤ, ∀ t ∈ Set.Icc (-ε) ε,
      c ≤ ‖1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * (u + I * (t : ℂ)))‖ := by
    intro n t ht
    have hebd := hε_bd t (abs_le.mpr ⟨ht.1, ht.2⟩)
    let w : ℂ := Complex.exp (2 * π * I * n * τ + 2 * π * I * u)
    have hwt : Complex.exp (2 * π * I * n * τ + 2 * π * I * (u + I * (t : ℂ))) =
        w * ((Real.exp (-2 * π * t) : ℝ) : ℂ) := by
      dsimp only [w]; rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring_nf; rw [I_sq]; ring
    rw [hwt]
    by_cases hw : ‖w‖ ≤ 2
    · have htri : ‖1 - w‖ - ‖w * (((Real.exp (-2 * π * t) : ℝ) : ℂ) - 1)‖ ≤
          ‖1 - w * ((Real.exp (-2 * π * t) : ℝ) : ℂ)‖ := by
        have hle := norm_add_le (1 - w * ((Real.exp (-2 * π * t) : ℝ) : ℂ))
          (w * (((Real.exp (-2 * π * t) : ℝ) : ℂ) - 1))
        rw [show (1 - w * ((Real.exp (-2 * π * t) : ℝ) : ℂ)) +
          w * (((Real.exp (-2 * π * t) : ℝ) : ℂ) - 1) = 1 - w by ring] at hle; linarith
      have hdiff : ‖w * (((Real.exp (-2 * π * t) : ℝ) : ℂ) - 1)‖ ≤ δ / 2 := by
        rw [norm_mul, show ((Real.exp (-2 * π * t) : ℝ) : ℂ) - 1 =
          (((Real.exp (-2 * π * t) - 1 : ℝ) : ℂ)) by push_cast; rfl, Complex.norm_real,
          Real.norm_eq_abs]
        have h1 : |Real.exp (-2 * π * t) - 1| ≤ δ / 4 := hebd.trans (min_le_left _ _)
        nlinarith [norm_nonneg w]
      exact (min_le_left _ _).trans (by linarith [hlow n])
    · push Not at hw
      have hrexp : 3 / 4 ≤ Real.exp (-2 * π * t) := by
        linarith [(abs_le.mp (hebd.trans (min_le_right _ _))).1]
      have hnorm : 3 / 2 ≤ ‖w * ((Real.exp (-2 * π * t) : ℝ) : ℂ)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; nlinarith
      have htri : ‖w * ((Real.exp (-2 * π * t) : ℝ) : ℂ)‖ - ‖(1 : ℂ)‖ ≤
          ‖1 - w * ((Real.exp (-2 * π * t) : ℝ) : ℂ)‖ := by
        have hle := norm_sub_le (1 : ℂ) (1 - w * ((Real.exp (-2 * π * t) : ℝ) : ℂ))
        rw [show (1 : ℂ) - (1 - w * ((Real.exp (-2 * π * t) : ℝ) : ℂ)) =
          w * ((Real.exp (-2 * π * t) : ℝ) : ℂ) by ring] at hle; linarith
      rw [norm_one] at htri
      exact (min_le_right _ _).trans (by linarith)
  have hsum_contOn : ContinuousOn
      (fun t : ℝ ↦ ∑' n : ℤ, (-1 : ℂ) ^ n *
        Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) /
        (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * (u + I * (t : ℂ)))))
      (Set.Icc (-ε) ε) := by
    refine continuousOn_tsum (u := fun n : ℤ ↦
        c⁻¹ * Real.exp (-(π * τ.im) * (n : ℝ) ^ 2 + (-(π * τ.im + 2 * π * v.im)) * (n : ℝ)))
      (fun n ↦ ContinuousOn.div continuousOn_const
        (continuousOn_const.sub (Complex.continuous_exp.comp (by fun_prop)).continuousOn)
        fun t ht hz0 ↦ by have hle := hden_low n t ht; rw [hz0, norm_zero] at hle; linarith)
      ((summable_exp_quad_lin hτ v.im).mul_left c⁻¹) fun n t ht ↦ ?_
    rw [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp,
      div_eq_inv_mul]
    have hre : (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v).re =
        -(π * τ.im) * (n : ℝ) ^ 2 + (-(π * τ.im + 2 * π * v.im)) * (n : ℝ) := by simp [sq]; ring
    rw [hre]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc (hden_low n t ht)) (Real.exp_nonneg _)
  have hsum_at : ContinuousAt
      (fun t : ℝ ↦ ∑' n : ℤ, (-1 : ℂ) ^ n *
        Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) /
        (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * (u + I * (t : ℂ))))) 0 :=
    hsum_contOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hfn : (fun t : ℝ ↦ appellLerchMu (u + I * (t : ℂ)) v τ) =
      fun t : ℝ ↦ Complex.exp (π * I * (u + I * (t : ℂ))) / jacobiThetaZwegers v τ *
        ∑' n : ℤ, (-1 : ℂ) ^ n *
          Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * v) /
          (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * (u + I * (t : ℂ)))) :=
    funext fun t ↦ appellLerchMu_def _ _ _
  rw [hfn]
  exact ((Complex.continuous_exp.comp (by fun_prop)).continuousAt.div_const _).mul hsum_at

private lemma continuousAt_appellLerchMu_vertical_right {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu : ∀ m l : ℤ, u ≠ m * τ + l) (hv : ∀ m l : ℤ, v ≠ m * τ + l) :
    ContinuousAt (fun t : ℝ ↦ appellLerchMu u (v + I * (t : ℂ)) τ) 0 := by
  obtain ⟨δ, hδ, hlow⟩ := exists_lower_bound_one_sub_exp_lin hτ hu
  let M : ℝ := |v.im| + 1
  have hsum_bd : Summable fun n : ℤ ↦
      δ⁻¹ * Real.exp (-(π * τ.im) * (n : ℝ) ^ 2 + (-(π * τ.im)) * (n : ℝ) +
        2 * π * M * |(n : ℝ)|) := by
    have hsum_add := (summable_exp_quad_lin hτ (-M)).add (summable_exp_quad_lin hτ M)
    refine (hsum_add.mul_left δ⁻¹).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (inv_nonneg.mpr hδ.le) (Real.exp_pos _).le) fun n ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hδ.le)
    rcases le_or_gt (0 : ℝ) (n : ℝ) with hnn | hnn
    · rw [abs_of_nonneg hnn]
      have : -(π * τ.im) * (n : ℝ) ^ 2 + -(π * τ.im) * (n : ℝ) + 2 * π * M * (n : ℝ) =
          -(π * τ.im) * (n : ℝ) ^ 2 + -(π * τ.im + 2 * π * -M) * (n : ℝ) := by ring
      rw [this]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_neg hnn]
      have : -(π * τ.im) * (n : ℝ) ^ 2 + -(π * τ.im) * (n : ℝ) + 2 * π * M * -(n : ℝ) =
          -(π * τ.im) * (n : ℝ) ^ 2 + -(π * τ.im + 2 * π * M) * (n : ℝ) := by ring
      rw [this]; exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hsum_contOn : ContinuousOn
      (fun t : ℝ ↦ ∑' n : ℤ, (-1 : ℂ) ^ n *
        Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * (v + I * (t : ℂ))) /
        (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * u)))
      (Set.Icc (-1 : ℝ) 1) := by
    refine continuousOn_tsum (u := fun n : ℤ ↦
        δ⁻¹ * Real.exp (-(π * τ.im) * (n : ℝ) ^ 2 + (-(π * τ.im)) * (n : ℝ) +
          2 * π * M * |(n : ℝ)|))
      (fun n ↦ (continuousOn_const.mul
        (Complex.continuous_exp.comp (by fun_prop)).continuousOn).div_const _)
      hsum_bd fun n t ht ↦ ?_
    rw [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_exp,
      div_eq_inv_mul]
    have hre : (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * (v + I * (t : ℂ))).re =
        -(π * τ.im) * (n : ℝ) ^ 2 + (-(π * τ.im)) * (n : ℝ) - 2 * π * (n : ℝ) * (v.im + t) := by
      simp [sq]; ring
    rw [hre]
    have ht_abs : |v.im + t| ≤ M := by
      calc |v.im + t| ≤ |v.im| + |t| := abs_add_le _ _
        _ ≤ M := by dsimp only [M]; linarith [abs_le.mpr ⟨ht.1, ht.2⟩]
    have hprod : -((n : ℝ) * (v.im + t)) ≤ M * |(n : ℝ)| := by
      calc -((n : ℝ) * (v.im + t)) ≤ |(n : ℝ) * (v.im + t)| := neg_le_abs _
        _ = |(n : ℝ)| * |v.im + t| := abs_mul _ _
        _ ≤ |(n : ℝ)| * M := mul_le_mul_of_nonneg_left ht_abs (abs_nonneg _)
        _ = M * |(n : ℝ)| := mul_comm _ _
    exact mul_le_mul (inv_anti₀ hδ (hlow n))
      (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos]))
      (Real.exp_nonneg _) (inv_nonneg.mpr hδ.le)
  have hsum_at : ContinuousAt
      (fun t : ℝ ↦ ∑' n : ℤ, (-1 : ℂ) ^ n *
        Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * (v + I * (t : ℂ))) /
        (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * u))) 0 :=
    hsum_contOn.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have hθ_at : ContinuousAt (fun t : ℝ ↦ jacobiThetaZwegers (v + I * (t : ℂ)) τ) 0 :=
    (continuous_jacobiThetaZwegers_vertical hτ).continuousAt
  have hθ0 : jacobiThetaZwegers (v + I * ((0 : ℝ) : ℂ)) τ ≠ 0 := by
    simpa using jacobiThetaZwegers_ne_zero hτ hv
  have hfn : (fun t : ℝ ↦ appellLerchMu u (v + I * (t : ℂ)) τ) =
      fun t : ℝ ↦ Complex.exp (π * I * u) / jacobiThetaZwegers (v + I * (t : ℂ)) τ *
        ∑' n : ℤ, (-1 : ℂ) ^ n *
          Complex.exp (π * I * ((n : ℂ) ^ 2 + n) * τ + 2 * π * I * n * (v + I * (t : ℂ))) /
          (1 - Complex.exp (2 * π * I * n * τ + 2 * π * I * u)) :=
    funext fun t ↦ appellLerchMu_def _ _ _
  rw [hfn]
  exact (continuousAt_const.div hθ_at hθ0).mul hsum_at

private lemma eventually_vertical_not_int_im {u τ : ℂ} (hτ : 0 < τ.im) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ m : ℤ, (u + I * (t : ℂ)).im ≠ m * τ.im := by
  let s : ℤ := ⌊u.im / τ.im⌋
  have hgap : 0 < ((s : ℝ) + 1) * τ.im - u.im := by
    have hlt := (div_lt_iff₀ hτ).mp (Int.lt_floor_add_one (u.im / τ.im)); linarith
  filter_upwards [Ioo_mem_nhdsGT hgap] with t ht m hEq
  have him : (u + I * (t : ℂ)).im = u.im + t := by simp
  rw [him] at hEq
  have hle : (s : ℝ) * τ.im ≤ u.im := (le_div_iff₀ hτ).mp (Int.floor_le _)
  have hm_gt : s < m := by
    exact_mod_cast (mul_lt_mul_iff_left₀ hτ).mp
      (by linarith [ht.1] : (s : ℝ) * τ.im < (m : ℝ) * τ.im)
  have hm_lt : m < s + 1 := by
    exact_mod_cast (mul_lt_mul_iff_left₀ hτ).mp
      (by linarith [ht.2] : (m : ℝ) * τ.im < ((s : ℝ) + 1) * τ.im)
  omega

/-- Proposition 2.2(c) (`propo:mutwidprops`, second equality) for the uncompleted Appell–Lerch
series: $\mu(v, u; \tau) = \mu(u, v; \tau)$ for $\tau \in \mathbb{H}$ and
$u, v \notin \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem appellLerchMu_swap {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu : ∀ m l : ℤ, u ≠ m * τ + l) (hv : ∀ m l : ℤ, v ≠ m * τ + l) :
    appellLerchMu v u τ = appellLerchMu u v τ := by
  have hstep1 : ∀ w : ℂ, (∀ m : ℤ, w.im ≠ m * τ.im) →
      ∀ z : ℂ, (∀ m l : ℤ, z ≠ m * τ + l) → appellLerchMu w z τ = appellLerchMu z w τ := by
    intro w hw_im z hz
    have hw : ∀ m l : ℤ, w ≠ m * τ + l := fun m l h ↦
      hw_im m (by have := congrArg Complex.im h; simpa using this)
    have h1 : Tendsto (fun t : ℝ ↦ appellLerchMu w (z + I * (t : ℂ)) τ)
        (𝓝[>] (0 : ℝ)) (𝓝 (appellLerchMu w z τ)) := by
      simpa using (continuousAt_appellLerchMu_vertical_right hτ hw hz).tendsto.mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ ↦ appellLerchMu (z + I * (t : ℂ)) w τ)
        (𝓝[>] (0 : ℝ)) (𝓝 (appellLerchMu z w τ)) := by
      simpa using (continuousAt_appellLerchMu_vertical_left (v := w) hτ hz).tendsto.mono_left
        nhdsWithin_le_nhds
    exact tendsto_nhds_unique (h1.congr' ((eventually_vertical_not_int_im (u := z) hτ).mono
      fun t ht ↦ appellLerchMu_swap_of_not_int_im hτ ht hw_im)) h2
  have h1 : Tendsto (fun t : ℝ ↦ appellLerchMu (v + I * (t : ℂ)) u τ)
      (𝓝[>] (0 : ℝ)) (𝓝 (appellLerchMu v u τ)) := by
    simpa using (continuousAt_appellLerchMu_vertical_left (v := u) hτ hv).tendsto.mono_left
      nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ ↦ appellLerchMu u (v + I * (t : ℂ)) τ)
      (𝓝[>] (0 : ℝ)) (𝓝 (appellLerchMu u v τ)) := by
    simpa using (continuousAt_appellLerchMu_vertical_right hτ hu hv).tendsto.mono_left
      nhdsWithin_le_nhds
  exact tendsto_nhds_unique (h1.congr' ((eventually_vertical_not_int_im (u := v) hτ).mono
    fun t ht ↦ hstep1 _ ht u hu)) h2

/-- Proposition 2.2(c) (`propo:mutwidprops`, second equality):
$\widetilde{\mu}(v, u; \tau) = \widetilde{\mu}(u, v; \tau)$ for $\tau \in \mathbb{H}$ and
$u, v \notin \mathbb{Z}\tau + \mathbb{Z}$. -/
theorem completedMu_swap {u v τ : ℂ} (hτ : 0 < τ.im)
    (hu : ∀ m l : ℤ, u ≠ m * τ + l) (hv : ∀ m l : ℤ, v ≠ m * τ + l) :
    completedMu v u τ = completedMu u v τ := by
  rw [completedMu_def, completedMu_def, appellLerchMu_swap hτ hu hv,
    show v - u = -(u - v) by ring, zwegersR_neg _ hτ]

end Papers.arxiv_2510_21157
