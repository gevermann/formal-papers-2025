module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Nicodeme, "Bounded Discrete
   Bridges", arXiv:2506.02982 (v3), https://arxiv.org/abs/2506.02982v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02982.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Int.GCD

/-!
# Periodic Walks, Derivative Symmetry, and Domination Along Rays

This module formalizes Section 5 of Pierre Nicodème, *Bounded Discrete Bridges*
(`arXiv:2506.02982v3`), covering:

1. Primitive `p`-th roots of unity `κ_ℓ = exp(2πiℓ/p)` (`periodRoot`) and their algebraic
   identities.
2. Remark 6 (`rem:pversusc`) and Example 4 (`ex:nored`): `p ∣ c + d`; for reduced walks,
   `gcd(p, c) = gcd(p, d) = 1`; and `P(u) = u^9 + u^3 + u^{-3}` has fundamental period `6`.
3. Lemma 3 (`lem:dPk`): periodic rotational symmetry of `P(u)` and all its complex derivatives
   `iteratedDeriv k W.evalP` at `κ_ℓ τ`.
4. Lemma 4 (`lem:Pchi`): explicit counterexamples (Motzkin and Dyck walks) refuting the literal
   reversed inequality `|1/P(u)| < 1/P(τ)`, together with the sharp repaired strict inequality
   `|P(u)| < P(r)` for `u = r exp(2πit/p)` with `t ∉ ℤ`.
5. Section 5.2 periodic root-of-unity cancellation and vanishing of `V_n = b_n^{<∞}` and
   `b_n^{>h}` whenever `p ∤ n` for a reduced walk.
6. Lemma 5 (`lem:pdomin`): strict root domination along each periodic ray `z = x κ_ℓ^c`
   (`0 < x < ρ`).

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2506_02982

public section

open scoped BigOperators Topology
open Finset

/-! ### 1. Periodic roots of unity -/

/-- The `p`-th root of unity `κ_ℓ = exp(2πiℓ/p)` associated with period `p` and index `ℓ`. -/
noncomputable def periodRoot (p : ℕ) (ℓ : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) / (p : ℂ))

lemma periodRoot_def (p : ℕ) (ℓ : ℤ) :
    periodRoot p ℓ = Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) / (p : ℂ)) := by
  unfold periodRoot; rfl

@[simp] lemma periodRoot_ne_zero (p : ℕ) (ℓ : ℤ) : periodRoot p ℓ ≠ 0 := Complex.exp_ne_zero _

@[simp] lemma norm_periodRoot (p : ℕ) (ℓ : ℤ) : ‖periodRoot p ℓ‖ = 1 := by
  rw [periodRoot_def, show 2 * (Real.pi : ℂ) * Complex.I * (ℓ : ℂ) / (p : ℂ) =
    (((2 * Real.pi * (ℓ : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

@[simp] lemma periodRoot_zero (p : ℕ) : periodRoot p 0 = 1 := by simp [periodRoot_def]

lemma periodRoot_add (p : ℕ) (ℓ₁ ℓ₂ : ℤ) :
    periodRoot p (ℓ₁ + ℓ₂) = periodRoot p ℓ₁ * periodRoot p ℓ₂ := by
  rw [periodRoot_def, periodRoot_def, periodRoot_def, ← Complex.exp_add]; congr 1; push_cast; ring

lemma periodRoot_neg (p : ℕ) (ℓ : ℤ) : periodRoot p (-ℓ) = (periodRoot p ℓ)⁻¹ := by
  rw [periodRoot_def, periodRoot_def, ← Complex.exp_neg]; congr 1; push_cast; ring

lemma periodRoot_zpow (p : ℕ) (ℓ m : ℤ) : (periodRoot p ℓ) ^ m = periodRoot p (m * ℓ) := by
  rw [periodRoot_def, periodRoot_def, ← Complex.exp_int_mul]; congr 1; push_cast; ring

lemma periodRoot_pow (p : ℕ) (ℓ : ℤ) (k : ℕ) :
    (periodRoot p ℓ) ^ k = periodRoot p ((k : ℤ) * ℓ) := by
  rw [← zpow_natCast, periodRoot_zpow]

lemma periodRoot_pow_p {p : ℕ} (hp : p ≠ 0) (ℓ : ℤ) : (periodRoot p ℓ) ^ p = 1 := by
  rw [periodRoot_pow, periodRoot_def]
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (((p : ℤ) * ℓ : ℤ) : ℂ) / (p : ℂ) =
    (ℓ : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; field_simp [hp']]
  exact Complex.exp_int_mul_two_pi_mul_I ℓ

lemma periodRoot_eq_one_iff {p : ℕ} (hp : 0 < p) (ℓ : ℤ) :
    periodRoot p ℓ = 1 ↔ (p : ℤ) ∣ ℓ := by
  rw [periodRoot_def, Complex.exp_eq_one_iff]
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  constructor
  · rintro ⟨n, hn⟩
    have h1 := (div_eq_iff hp').mp hn
    have hmul : (ℓ : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        (((p : ℤ) * n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; linear_combination h1
    exact ⟨n, Int.cast_injective (mul_right_cancel₀ hpi hmul)⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; field_simp [hp']⟩

/-! ### 2. Remark 6 (`rem:pversusc`) and Example 4 (`ex:nored`) -/

/-- The fundamental period of any directed walk divides `c + d` (`rhbridge.tex:1639`). -/
theorem DirectedWalk.fundamentalPeriod_dvd_c_add_d (W : DirectedWalk) :
    W.fundamentalPeriod ∣ W.c + W.d := by
  have hdvd : (W.fundamentalPeriod : ℤ) ∣ (W.d : ℤ) + W.c :=
    (W.admitsPeriod_iff.mp W.admitsPeriod_fundamentalPeriod).2 (W.d : ℤ) W.d_mem_jumpSet
  rw [show (W.d : ℤ) + W.c = ((W.c + W.d : ℕ) : ℤ) by push_cast; ring] at hdvd
  exact Int.ofNat_dvd.mp hdvd

/-- Remark 6 (`rem:pversusc`, `rhbridge.tex:1654`): for a reduced walk, the fundamental period
`p` is coprime to `c`. -/
theorem DirectedWalk.coprime_period_c_of_reduced (W : DirectedWalk) (hred : W.IsReduced) :
    Nat.Coprime W.fundamentalPeriod W.c := by
  rw [Nat.Coprime]; set g : ℕ := Nat.gcd W.fundamentalPeriod W.c
  have hper := (W.admitsPeriod_iff.mp W.admitsPeriod_fundamentalPeriod).2
  have hg_dvd : g ∣ W.jumpSet.gcd Int.natAbs := Finset.dvd_gcd fun j hj => by
    have hd1 : (g : ℤ) ∣ j + W.c :=
      dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)) (hper j hj)
    have hd2 : (g : ℤ) ∣ W.c := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
    exact Int.ofNat_dvd_left.mp (by simpa using dvd_sub hd1 hd2)
  rw [W.isReduced_iff.mp hred] at hg_dvd; exact Nat.dvd_one.mp hg_dvd

/-- Remark 6 (`rem:pversusc`, `rhbridge.tex:1654`): for a reduced walk, the fundamental period
`p` is coprime to `d`. -/
theorem DirectedWalk.coprime_period_d_of_reduced (W : DirectedWalk) (hred : W.IsReduced) :
    Nat.Coprime W.fundamentalPeriod W.d := by
  rw [Nat.Coprime]; set g : ℕ := Nat.gcd W.fundamentalPeriod W.d
  have hg_p : g ∣ W.fundamentalPeriod := Nat.gcd_dvd_left _ _
  have hg_c : g ∣ W.c :=
    (Nat.dvd_add_left (Nat.gcd_dvd_right _ _)).mp (dvd_trans hg_p W.fundamentalPeriod_dvd_c_add_d)
  have hg_gcd : g ∣ Nat.gcd W.fundamentalPeriod W.c := Nat.dvd_gcd hg_p hg_c
  rw [(W.coprime_period_c_of_reduced hred).gcd_eq_one] at hg_gcd; exact Nat.dvd_one.mp hg_gcd

/-- Example 4 (`ex:nored`, `rhbridge.tex:1640–1646`): the walk `P(u) = u^9 + u^3 + u^{-3}` has
fundamental period `6` and is not reduced. -/
theorem exampleNonReducedWalk_period :
    exampleNonReducedWalk.fundamentalPeriod = 6 ∧ ¬ exampleNonReducedWalk.IsReduced := by
  constructor
  · rw [DirectedWalk.fundamentalPeriod_def, exampleNonReducedWalk_c, exampleNonReducedWalk_jumpSet]
    decide
  · rw [DirectedWalk.isReduced_iff, exampleNonReducedWalk_jumpSet]; decide

/-! ### 3. Lemma 3 (`lem:dPk`) — Periodic Derivative Symmetry -/

/-- Rotational symmetry of the characteristic Laurent polynomial under multiplication by a
period root of unity (`eq:PPu`, `rhbridge.tex:1679–1681`). -/
theorem DirectedWalk.evalP_mul_periodRoot (W : DirectedWalk) {p : ℕ} (hp : W.AdmitsPeriod p)
    (ℓ : ℤ) (u : ℂ) :
    W.evalP (periodRoot p ℓ * u) = (periodRoot p ℓ) ^ (-(W.c : ℤ)) * W.evalP u := by
  rcases W.admitsPeriod_iff.mp hp with ⟨hp_pos, hdvd⟩
  rw [W.evalP_def, W.evalP_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hw : W.weight j = 0
  · simp [hw]
  · have hmem : j ∈ W.jumpSet :=
      W.mem_jumpSet_iff.mpr (lt_of_le_of_ne (W.weight_nonneg j) (Ne.symm hw))
    rcases hdvd j hmem with ⟨m, hm⟩
    have hκ : periodRoot p ℓ ≠ 0 := periodRoot_ne_zero p ℓ
    have hpow_one : (periodRoot p ℓ) ^ (j + W.c) = 1 := by
      rw [hm, zpow_mul, zpow_natCast, periodRoot_pow_p (Nat.ne_of_gt hp_pos) ℓ, one_zpow]
    have hpow_j : (periodRoot p ℓ) ^ j = (periodRoot p ℓ) ^ (-(W.c : ℤ)) := by
      calc
        (periodRoot p ℓ) ^ j = (periodRoot p ℓ) ^ (-(W.c : ℤ) + (j + W.c)) := by congr 1; ring
        _ = (periodRoot p ℓ) ^ (-(W.c : ℤ)) * (periodRoot p ℓ) ^ (j + W.c) := zpow_add₀ hκ _ _
        _ = (periodRoot p ℓ) ^ (-(W.c : ℤ)) := by rw [hpow_one, mul_one]
    rw [mul_zpow, hpow_j]
    ring

private lemma deriv_comp_const_mul_eq (c u : ℂ) (hc : c ≠ 0) (g : ℂ → ℂ) :
    deriv (fun w : ℂ => g (c * w)) u = c * deriv g (c * u) := by
  by_cases hg : DifferentiableAt ℂ g (c * u)
  · have hmul : HasDerivAt (fun w : ℂ => c * w) c u := by
      simpa using (hasDerivAt_id u).const_mul c
    have hcomp : HasDerivAt (fun w : ℂ => g (c * w)) (deriv g (c * u) * c) u :=
      hg.hasDerivAt.comp u hmul
    rw [hcomp.deriv, mul_comm]
  · have hnot : ¬ DifferentiableAt ℂ (fun w : ℂ => g (c * w)) u := by
      intro hdiff
      apply hg
      have hdiff' : DifferentiableAt ℂ (fun w : ℂ => g (c * w)) (c⁻¹ * (c * u)) := by
        simpa [inv_mul_cancel_left₀ hc] using hdiff
      have hcomp : DifferentiableAt ℂ (fun w : ℂ => g (c * (c⁻¹ * w))) (c * u) :=
        hdiff'.comp (c * u) ((differentiableAt_id).const_mul c⁻¹)
      have heq : (fun w : ℂ => g (c * (c⁻¹ * w))) = g := by ext w; rw [mul_inv_cancel_left₀ hc]
      rwa [heq] at hcomp
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hg, mul_zero]

/-- Rotational symmetry of all complex derivatives `iteratedDeriv k W.evalP` under a period root
of unity (`lem:dPk`, `rhbridge.tex:1712–1720`). -/
theorem DirectedWalk.iteratedDeriv_evalP_mul_periodRoot (W : DirectedWalk) {p : ℕ}
    (hp : W.AdmitsPeriod p) (ℓ : ℤ) (k : ℕ) {u : ℂ} (hu : u ≠ 0) :
    iteratedDeriv k W.evalP (periodRoot p ℓ * u) =
      (periodRoot p ℓ) ^ (-(W.c : ℤ) - (k : ℤ)) * iteratedDeriv k W.evalP u := by
  induction k generalizing u with
  | zero => simpa using W.evalP_mul_periodRoot hp ℓ u
  | succ k ih =>
    set κ : ℂ := periodRoot p ℓ
    have hκ : κ ≠ 0 := periodRoot_ne_zero p ℓ
    have hev : (fun w : ℂ => iteratedDeriv k W.evalP (κ * w)) =ᶠ[𝓝 u]
        (fun w : ℂ => κ ^ (-(W.c : ℤ) - (k : ℤ)) * iteratedDeriv k W.evalP w) := by
      filter_upwards [isOpen_ne.mem_nhds hu] with w hw
      exact ih hw
    have hderiv := hev.deriv_eq
    rw [deriv_comp_const_mul_eq κ u hκ (iteratedDeriv k W.evalP),
      deriv_const_mul_field (κ ^ (-(W.c : ℤ) - (k : ℤ)))] at hderiv
    rw [iteratedDeriv_succ]
    have hcancel : deriv (iteratedDeriv k W.evalP) (κ * u) =
        κ⁻¹ * (κ ^ (-(W.c : ℤ) - (k : ℤ)) * deriv (iteratedDeriv k W.evalP) u) := by
      rw [← hderiv, inv_mul_cancel_left₀ hκ]
    rw [hcancel, ← mul_assoc]
    congr 1
    rw [← zpow_neg_one, ← zpow_add₀ hκ]
    congr 1; push_cast; ring

private lemma DirectedWalk.jumpSet_subset_jumpRange (W : DirectedWalk) {j : ℤ}
    (hj : j ∈ W.jumpSet) : j ∈ W.jumpRange := by
  rw [W.jumpSet_def] at hj
  exact Finset.mem_of_mem_filter j hj

private lemma DirectedWalk.derivPReal_add_mul_deriv2PReal_pos (W : DirectedWalk) {r : ℝ}
    (hr : 0 < r) : 0 < W.derivPReal r + r * W.deriv2PReal r := by
  have hr_ne : r ≠ 0 := ne_of_gt hr
  have hsum : W.derivPReal r + r * W.deriv2PReal r =
      ∑ j ∈ W.jumpRange, (W.weight j : ℝ) * (j : ℝ) ^ 2 * r ^ (j - 1) := by
    rw [W.derivPReal_def, W.deriv2PReal_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpow : r * r ^ (j - 2) = r ^ (j - 1) := by
      rw [← zpow_one_add₀ hr_ne]; congr 1; omega
    calc
      (W.weight j : ℝ) * (j : ℝ) * r ^ (j - 1) +
          r * ((W.weight j : ℝ) * (j : ℝ) * ((j : ℝ) - 1) * r ^ (j - 2))
          = (W.weight j : ℝ) * (j : ℝ) * r ^ (j - 1) +
            (W.weight j : ℝ) * (j : ℝ) * ((j : ℝ) - 1) * (r * r ^ (j - 2)) := by ring
      _ = (W.weight j : ℝ) * (j : ℝ) ^ 2 * r ^ (j - 1) := by rw [hpow]; ring
  rw [hsum]
  have hd_mem : (W.d : ℤ) ∈ W.jumpRange := W.jumpSet_subset_jumpRange W.d_mem_jumpSet
  have hnonneg : ∀ j ∈ W.jumpRange, 0 ≤ (W.weight j : ℝ) * (j : ℝ) ^ 2 * r ^ (j - 1) := fun j _ =>
    mul_nonneg (mul_nonneg (Rat.cast_nonneg.mpr (W.weight_nonneg j)) (sq_nonneg _))
      (le_of_lt (zpow_pos hr _))
  have hd_pos : 0 < (W.weight (W.d : ℤ) : ℝ) * ((W.d : ℤ) : ℝ) ^ 2 * r ^ ((W.d : ℤ) - 1) := by
    have hd' : (0 : ℝ) < ((W.d : ℤ) : ℝ) := by exact_mod_cast W.hd
    exact mul_pos (mul_pos (Rat.cast_pos.mpr W.weight_d_pos) (by positivity)) (zpow_pos hr _)
  exact lt_of_lt_of_le hd_pos (Finset.single_le_sum hnonneg hd_mem)

private lemma DirectedWalk.deriv2PReal_pos_of_derivPReal_eq_zero (W : DirectedWalk) {τ : ℝ}
    (hτ : 0 < τ) (hcrit : W.derivPReal τ = 0) : 0 < W.deriv2PReal τ := by
  have h := W.derivPReal_add_mul_deriv2PReal_pos hτ
  rw [hcrit, zero_add] at h
  exact pos_of_mul_pos_right h (le_of_lt hτ)

private lemma DirectedWalk.iteratedDeriv_one_evalP (W : DirectedWalk) {u : ℂ} (hu : u ≠ 0) :
    iteratedDeriv 1 W.evalP u = W.derivP u := by
  rw [iteratedDeriv_one]
  exact (W.hasDerivAt_evalP hu).deriv

private lemma DirectedWalk.iteratedDeriv_two_evalP (W : DirectedWalk) {u : ℂ} (hu : u ≠ 0) :
    iteratedDeriv 2 W.evalP u = W.deriv2P u := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ]
  have hev : iteratedDeriv 1 W.evalP =ᶠ[𝓝 u] W.derivP := by
    filter_upwards [isOpen_ne.mem_nhds hu] with w hw
    exact W.iteratedDeriv_one_evalP hw
  rw [hev.deriv_eq]
  exact (W.hasDerivAt_derivP hu).deriv

/-- Lemma 3 (`lem:dPk`, `rhbridge.tex:1712–1720`): periodic derivative identities at the
saddle points `κ_ℓ τ` (`τ > 0`, `P'(τ) = 0`), together with nonvanishing of `P''(κ_ℓ τ)`. -/
theorem lemma_dPk (W : DirectedWalk) {p : ℕ} (hp : W.AdmitsPeriod p) (ℓ : ℤ) {τ : ℝ}
    (hτ : 0 < τ) (hcrit : W.derivPReal τ = 0) :
    W.evalP (periodRoot p ℓ * (τ : ℂ)) = W.evalP (τ : ℂ) / (periodRoot p ℓ) ^ W.c ∧
    W.derivP (periodRoot p ℓ * (τ : ℂ)) = 0 ∧
    (∀ k : ℕ, iteratedDeriv k W.evalP (periodRoot p ℓ * (τ : ℂ)) =
      (periodRoot p ℓ) ^ (-(W.c : ℤ) - (k : ℤ)) * iteratedDeriv k W.evalP (τ : ℂ)) ∧
    W.deriv2P (periodRoot p ℓ * (τ : ℂ)) ≠ 0 := by
  have hτ_ne : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hτ)
  have hκτ_ne : periodRoot p ℓ * (τ : ℂ) ≠ 0 := mul_ne_zero (periodRoot_ne_zero p ℓ) hτ_ne
  refine ⟨?_, ?_, fun k => W.iteratedDeriv_evalP_mul_periodRoot hp ℓ k hτ_ne, ?_⟩
  · rw [W.evalP_mul_periodRoot hp ℓ (τ : ℂ), zpow_neg, zpow_natCast, div_eq_inv_mul]
  · rw [← W.iteratedDeriv_one_evalP hκτ_ne, W.iteratedDeriv_evalP_mul_periodRoot hp ℓ 1 hτ_ne,
      W.iteratedDeriv_one_evalP hτ_ne, W.derivP_ofReal, hcrit, Complex.ofReal_zero, mul_zero]
  · rw [← W.iteratedDeriv_two_evalP hκτ_ne, W.iteratedDeriv_evalP_mul_periodRoot hp ℓ 2 hτ_ne,
      W.iteratedDeriv_two_evalP hτ_ne, W.deriv2P_ofReal]
    exact mul_ne_zero (zpow_ne_zero _ (periodRoot_ne_zero p ℓ))
      (Complex.ofReal_ne_zero.mpr (ne_of_gt (W.deriv2PReal_pos_of_derivPReal_eq_zero hτ hcrit)))

/-! ### 4. Lemma 4 (`lem:Pchi`) — Disproof of Literal Inequality and Sharp Repair -/

private lemma half_ne_int (k : ℤ) : (1 / 2 : ℝ) ≠ (k : ℝ) := by
  intro hk
  have h2 : ((1 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; linarith
  have h2z : (1 : ℤ) = 2 * k := Int.cast_injective h2
  omega

/-- Counterexample refuting the literal reversed inequality `|1/P(u)| < 1/P(τ)` in Lemma 4
(`lem:Pchi`, `eq:Pchi`, `rhbridge.tex:1796–1807`): for the aperiodic reduced Motzkin walk
`P(u) = u + 1 + u^{-1}` (`p = 1`, `τ = 1`), at `t = 1/2 ∉ ℤ` and
`u = exp(2πi t / p) = -1`, one has `|1/P(u)| = 1 > 1/3 = |1/P(1)|`. -/
theorem lemma_Pchi_literal_false_motzkin :
    let t : ℝ := 1 / 2
    let u : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) /
      (motzkinWalk.fundamentalPeriod : ℂ))
    motzkinWalk.SatisfiesAssumption1 ∧ motzkinWalk.IsAperiodic ∧ motzkinWalk.IsReduced ∧
    motzkinWalk.fundamentalPeriod = 1 ∧ motzkinWalk.derivPReal 1 = 0 ∧
    (∀ k : ℤ, t ≠ (k : ℝ)) ∧
    u = -1 ∧ ‖(motzkinWalk.evalP u)⁻¹‖ = 1 ∧ ‖(motzkinWalk.evalP 1)⁻¹‖ = 1 / 3 ∧
    ¬ (‖(motzkinWalk.evalP u)⁻¹‖ < ‖(motzkinWalk.evalP 1)⁻¹‖) := by
  have hst := motzkinWalk_standing_hypotheses
  have hp1 : motzkinWalk.fundamentalPeriod = 1 := motzkinWalk.isAperiodic_iff.mp hst.2.1
  have hu : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) /
      (motzkinWalk.fundamentalPeriod : ℂ)) = -1 := by
    rw [hp1, show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) / ((1 : ℕ) : ℂ) =
      (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
  have hcrit : motzkinWalk.derivPReal 1 = 0 := by
    have h := motzkinWalk_derivP 1
    rw [← Complex.ofReal_one, motzkinWalk.derivP_ofReal] at h
    exact Complex.ofReal_eq_zero.mp (by simpa using h)
  have heval_u : ‖(motzkinWalk.evalP (-1))⁻¹‖ = 1 := by rw [motzkinWalk_evalP]; norm_num
  have heval_1 : ‖(motzkinWalk.evalP 1)⁻¹‖ = 1 / 3 := by
    rw [motzkinWalk_evalP, show ((1 : ℂ)⁻¹ + 1 + 1)⁻¹ = ((1 / 3 : ℝ) : ℂ) by push_cast; norm_num,
      Complex.norm_of_nonneg (by norm_num)]
  refine ⟨hst.1, hst.2.1, hst.2.2, hp1, hcrit, half_ne_int, hu, ?_, heval_1, ?_⟩
  · rw [hu]; exact heval_u
  · rw [hu, heval_u, heval_1]; norm_num

/-- Second counterexample to Lemma 4 (`lem:Pchi`, `eq:Pchi`, `rhbridge.tex:1796–1807`): for the
periodic reduced Dyck walk `P(u) = u + u^{-1}` (`p = 2`, `τ = 1`), at `t = 1/2 ∉ ℤ` and
`u = exp(2πi t / 2) = i`, we have `P(u) = 0`, so `1/P(u)` has a pole on `|u| = τ`. -/
theorem lemma_Pchi_literal_false_dyck :
    let t : ℝ := 1 / 2
    let u : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) /
      (dyckWalk.fundamentalPeriod : ℂ))
    dyckWalk.SatisfiesAssumption1 ∧ dyckWalk.fundamentalPeriod = 2 ∧ dyckWalk.IsReduced ∧
    dyckWalk.derivPReal 1 = 0 ∧ (∀ k : ℤ, t ≠ (k : ℝ)) ∧
    u = Complex.I ∧ dyckWalk.evalP u = 0 := by
  have hst := dyckWalk_standing_hypotheses
  have hu : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) /
      (dyckWalk.fundamentalPeriod : ℂ)) = Complex.I := by
    rw [hst.2.1, show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) / ((2 : ℕ) : ℂ) =
      ((Real.pi : ℂ) / 2) * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have hcrit : dyckWalk.derivPReal 1 = 0 := by
    have h := dyckWalk_derivP 1
    rw [← Complex.ofReal_one, dyckWalk.derivP_ofReal] at h
    exact Complex.ofReal_eq_zero.mp (by simpa using h)
  refine ⟨hst.1, hst.2.1, hst.2.2, hcrit, half_ne_int, hu, ?_⟩
  rw [hu, dyckWalk_evalP]; simp

private lemma exists_int_of_finset_gcd {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (x : ℝ) (h : ∀ i ∈ s, ∃ m : ℤ, (f i : ℝ) * x = (m : ℝ)) :
    ∃ m : ℤ, ((s.gcd f : ℕ) : ℝ) * x = (m : ℝ) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    rcases h a (Finset.mem_insert_self a s) with ⟨m₁, hm₁⟩
    rcases ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) with ⟨m₂, hm₂⟩
    set g : ℕ := s.gcd f
    have hbez : ((Nat.gcd (f a) g : ℕ) : ℤ) =
        (f a : ℤ) * Nat.gcdA (f a) g + (g : ℤ) * Nat.gcdB (f a) g :=
      Nat.gcd_eq_gcd_ab (f a) g
    have hbezR : ((Nat.gcd (f a) g : ℕ) : ℝ) =
        (f a : ℝ) * (Nat.gcdA (f a) g : ℝ) + (g : ℝ) * (Nat.gcdB (f a) g : ℝ) := by
      exact_mod_cast hbez
    refine ⟨m₁ * Nat.gcdA (f a) g + m₂ * Nat.gcdB (f a) g, ?_⟩
    rw [Finset.gcd_insert]
    change ((Nat.gcd (f a) g : ℕ) : ℝ) * x = _
    rw [hbezR]
    push_cast
    linear_combination (Nat.gcdA (f a) g : ℝ) * hm₁ + (Nat.gcdB (f a) g : ℝ) * hm₂

private lemma complex_eq_one_of_norm_eq_one_of_re_eq_one {z : ℂ} (hn : ‖z‖ = 1) (hre : z.re = 1) :
    z = 1 := by
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h1 : Complex.normSq z = ‖z‖ ^ 2 := (Complex.sq_norm z).symm
    rw [hn, one_pow, Complex.normSq_apply] at h1; linarith
  exact Complex.ext hre (by rw [hre] at hsq; simp only [Complex.one_im]; nlinarith)

private lemma DirectedWalk.evalPReal_pos (W : DirectedWalk) {r : ℝ} (hr : 0 < r) :
    0 < W.evalPReal r := by
  rw [W.evalPReal_def]
  have hnonneg : ∀ j ∈ W.jumpRange, 0 ≤ (W.weight j : ℝ) * r ^ j := fun j _ =>
    mul_nonneg (Rat.cast_nonneg.mpr (W.weight_nonneg j)) (le_of_lt (zpow_pos hr j))
  exact lt_of_lt_of_le (mul_pos (Rat.cast_pos.mpr W.weight_d_pos) (zpow_pos hr _))
    (Finset.single_le_sum hnonneg (W.jumpSet_subset_jumpRange W.d_mem_jumpSet))

/-- Sharp repair of Lemma 4 (`lem:Pchi`, `rhbridge.tex:1796–1807`): for every directed walk `W`,
every radius `r > 0`, and every non-integer `t ∉ ℤ`, setting `p = W.fundamentalPeriod` and
`u = r exp(2πit/p)`, one has the strict inequality `‖P(u)‖ < P(r)`. -/
theorem lemma_Pchi_repaired (W : DirectedWalk) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : ∀ k : ℤ, t ≠ (k : ℝ)) :
    ‖W.evalP ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) /
      (W.fundamentalPeriod : ℂ)))‖ < W.evalPReal r := by
  set p : ℕ := W.fundamentalPeriod
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt W.fundamentalPeriod_pos)
  set θ : ℝ := 2 * Real.pi * t / (p : ℝ)
  set u : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / (p : ℂ))
  have hu_eq : u = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    simp only [u, θ]; congr 2; push_cast; ring
  let a : ℤ → ℝ := fun j => (W.weight j : ℝ) * r ^ j
  let ω : ℤ → ℂ := fun j => Complex.exp ((((j : ℝ) * θ : ℝ) : ℂ) * Complex.I)
  have ha_nonneg : ∀ j, 0 ≤ a j := fun j =>
    mul_nonneg (Rat.cast_nonneg.mpr (W.weight_nonneg j)) (le_of_lt (zpow_pos hr j))
  have hω_norm : ∀ j, ‖ω j‖ = 1 := fun j => Complex.norm_exp_ofReal_mul_I _
  have heval_u : W.evalP u = ∑ j ∈ W.jumpRange, (a j : ℂ) * ω j := by
    rw [W.evalP_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hu_eq, mul_zpow, ← Complex.exp_int_mul, ← mul_assoc,
      show (W.weight j : ℂ) * (r : ℂ) ^ j = (a j : ℂ) by simp [a]]
    congr 2; push_cast; ring
  have heval_r : W.evalPReal r = ∑ j ∈ W.jumpRange, a j := W.evalPReal_def r
  have hle : ‖W.evalP u‖ ≤ W.evalPReal r := by
    rw [heval_u, heval_r]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [norm_mul, Complex.norm_of_nonneg (ha_nonneg j), hω_norm j, mul_one]
  refine lt_of_le_of_ne hle fun heq => ?_
  set R : ℝ := W.evalPReal r
  have hR_pos : 0 < R := W.evalPReal_pos hr
  set ζ : ℂ := W.evalP u / (R : ℂ)
  have hζ_norm : ‖ζ‖ = 1 := by
    rw [norm_div, heq, Complex.norm_of_nonneg (le_of_lt hR_pos), div_self (ne_of_gt hR_pos)]
  have hζ_ne : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ_norm; norm_num at hζ_norm
  have hprod : ζ⁻¹ * W.evalP u = (R : ℂ) := by
    have hu_ne : W.evalP u ≠ 0 := by intro h0; rw [h0, norm_zero] at heq; linarith
    simp only [ζ, inv_div]
    field_simp [hu_ne, Complex.ofReal_ne_zero.mpr (ne_of_gt hR_pos)]
  have hre_sum : ∑ j ∈ W.jumpRange, a j * (1 - (ζ⁻¹ * ω j).re) = 0 := by
    have hre2 : (ζ⁻¹ * W.evalP u).re = ∑ j ∈ W.jumpRange, a j * (ζ⁻¹ * ω j).re := by
      rw [heval_u, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show ζ⁻¹ * ((a j : ℂ) * ω j) = (a j : ℂ) * (ζ⁻¹ * ω j) by ring, Complex.re_ofReal_mul]
    have hdiff : (∑ j ∈ W.jumpRange, a j) - ∑ j ∈ W.jumpRange, a j * (ζ⁻¹ * ω j).re = 0 := by
      rw [← heval_r, ← hre2, hprod, Complex.ofReal_re, sub_self]
    rw [← Finset.sum_sub_distrib] at hdiff
    convert hdiff using 2 with j; ring
  have hre_nonneg : ∀ j ∈ W.jumpRange, 0 ≤ a j * (1 - (ζ⁻¹ * ω j).re) := fun j _ => by
    have h1 : (ζ⁻¹ * ω j).re ≤ ‖ζ⁻¹ * ω j‖ := Complex.re_le_norm _
    rw [norm_mul, norm_inv, hζ_norm, hω_norm j, inv_one, mul_one] at h1
    exact mul_nonneg (ha_nonneg j) (by linarith)
  have hω_eq : ∀ j ∈ W.jumpSet, ω j = ζ := by
    intro j hj
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hre_nonneg).mp hre_sum j
      (W.jumpSet_subset_jumpRange hj)
    have haj_pos : 0 < a j :=
      mul_pos (Rat.cast_pos.mpr (W.mem_jumpSet_iff.mp hj)) (zpow_pos hr j)
    have hre_eq : (ζ⁻¹ * ω j).re = 1 := by rcases mul_eq_zero.mp hzero with h0 | h1 <;> linarith
    have hnorm1 : ‖ζ⁻¹ * ω j‖ = 1 := by
      rw [norm_mul, norm_inv, hζ_norm, hω_norm j, inv_one, mul_one]
    have h1 := complex_eq_one_of_norm_eq_one_of_re_eq_one hnorm1 hre_eq
    rw [← mul_inv_cancel_left₀ hζ_ne (ω j), h1, mul_one]
  have hint_each : ∀ j ∈ W.jumpSet, ∃ m : ℤ, (((j + W.c).natAbs : ℕ) : ℝ) * (t / (p : ℝ)) = m := by
    intro j hj
    have h1 : ω j * (ω (-(W.c : ℤ)))⁻¹ = 1 := by
      rw [hω_eq j hj, hω_eq (-(W.c : ℤ)) W.neg_c_mem_jumpSet, mul_inv_cancel₀ hζ_ne]
    have hexp1 : Complex.exp ((((j + W.c : ℤ) : ℝ) * θ : ℂ) * Complex.I) = 1 := by
      rw [← h1]; simp only [ω, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
    rcases Complex.exp_eq_one_iff.mp hexp1 with ⟨m, hm⟩
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hmul : (((j + W.c : ℤ) : ℝ) * (t / (p : ℝ)) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [← hm]; simp only [θ]; push_cast; ring
    have hR : ((j + W.c : ℤ) : ℝ) * (t / (p : ℝ)) = (m : ℝ) :=
      Complex.ofReal_injective (by simpa using mul_right_cancel₀ hpi hmul)
    have hnonneg : 0 ≤ j + W.c := by
      have hge := (W.mem_jumpRange_iff.mp (W.jumpSet_subset_jumpRange hj)).1; omega
    have hz : ((j + W.c).natAbs : ℤ) = j + W.c := Int.natAbs_of_nonneg hnonneg
    have habs : (((j + W.c).natAbs : ℕ) : ℝ) = ((j + W.c : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, hz]
    exact ⟨m, by rw [habs]; exact hR⟩
  rcases exists_int_of_finset_gcd W.jumpSet (fun j => (j + W.c).natAbs) (t / (p : ℝ))
      hint_each with ⟨m, hm⟩
  rw [W.fundamentalPeriod_def.symm, mul_div_cancel₀ t hp_ne] at hm
  exact ht m hm

/-- Reciprocal form of the repaired Lemma 4 (`lem:Pchi`): whenever `P(u) ≠ 0` for
`u = r exp(2πit/p)` with `t ∉ ℤ`, `|1/P(u)|` is strictly greater than `|1/P(r)|` (so `|1/P|`
attains its minimum, not maximum, at `κ_ℓ r`). -/
theorem lemma_Pchi_repaired_inv (W : DirectedWalk) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : ∀ k : ℤ, t ≠ (k : ℝ))
    (hne : W.evalP ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) /
      (W.fundamentalPeriod : ℂ))) ≠ 0) :
    ‖(W.evalP (r : ℂ))⁻¹‖ <
      ‖(W.evalP ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) /
        (W.fundamentalPeriod : ℂ))))⁻¹‖ := by
  have hlt := lemma_Pchi_repaired W hr ht
  rw [norm_inv, norm_inv, W.evalP_ofReal, Complex.norm_of_nonneg (le_of_lt (W.evalPReal_pos hr))]
  exact inv_strictAnti₀ (norm_pos_iff.mpr hne) hlt

/-! ### 5. Periodic Root-of-Unity Cancellation (§5.2, `rhbridge.tex:1836–1867`) -/

/-- Periodic root-of-unity sum identity (§5.2, `rhbridge.tex:1836–1867`): for `p > 0` coprime to
`c`, `∑_{ℓ=0}^{p-1} κ_ℓ^{-cn}` equals `p` when `p ∣ n` and `0` otherwise. -/
theorem sum_periodRoot_neg_mul {p : ℕ} (hp : 0 < p) {c : ℕ} (hcop : Nat.Coprime p c) (n : ℕ) :
    ∑ ℓ ∈ Finset.range p, (periodRoot p (ℓ : ℤ)) ^ (-(c * n : ℤ)) =
      if p ∣ n then (p : ℂ) else 0 := by
  set r : ℂ := periodRoot p (-(c * n : ℤ))
  have hrew : ∀ ℓ : ℕ, (periodRoot p (ℓ : ℤ)) ^ (-(c * n : ℤ)) = r ^ ℓ := fun ℓ => by
    rw [periodRoot_zpow, periodRoot_pow]; congr 1; ring
  simp_rw [hrew]
  split_ifs with hdvd
  · have hr1 : r = 1 := by
      rw [periodRoot_eq_one_iff hp]
      rcases hdvd with ⟨k, rfl⟩
      exact ⟨-((c : ℤ) * (k : ℤ)), by push_cast; ring⟩
    simp [hr1]
  · have hr_ne : r ≠ 1 := by
      intro hr1
      have hzdvd : (p : ℤ) ∣ ((c * n : ℕ) : ℤ) := by
        simpa [Nat.cast_mul] using dvd_neg.mp ((periodRoot_eq_one_iff hp _).mp hr1)
      exact hdvd (hcop.dvd_of_dvd_mul_left (Int.ofNat_dvd.mp hzdvd))
    rw [geom_sum_eq hr_ne, periodRoot_pow_p (Nat.ne_of_gt hp) _, sub_self, zero_div]

/-- For a reduced walk of fundamental period `p`, there are no bridges of length `n` unless
`p ∣ n`, so `V_n = b_n^{<∞} = 0` whenever `p ∤ n` (§5.2, `rhbridge.tex:1863–1864`). -/
theorem DirectedWalk.unboundedBridgeCount_eq_zero_of_not_dvd (W : DirectedWalk)
    (hred : W.IsReduced) {n : ℕ} (hndvd : ¬ W.fundamentalPeriod ∣ n) :
    W.unboundedBridgeCount n = 0 := by
  rw [W.unboundedBridgeCount_def]
  refine Finset.sum_eq_zero fun s _ => ?_
  split_ifs with hbridge
  · by_contra hw
    rw [W.walkWeight_def] at hw
    have hstep_pos : ∀ i : Fin n, (s i).1 ∈ W.jumpSet := fun i =>
      W.mem_jumpSet_iff.mpr (lt_of_le_of_ne (W.weight_nonneg _)
        (fun h0 => hw (Finset.prod_eq_zero (Finset.mem_univ i) h0.symm)))
    have hper := (W.admitsPeriod_iff.mp W.admitsPeriod_fundamentalPeriod).2
    have hdvd_sum : (W.fundamentalPeriod : ℤ) ∣ ∑ i : Fin n, ((s i).1 + (W.c : ℤ)) :=
      Finset.dvd_sum fun i _ => hper (s i).1 (hstep_pos i)
    have hbridge_sum : ∑ i : Fin n, (s i).1 = 0 := by
      rw [← partialSum_last]; exact isBridge_iff.mp hbridge
    have hdvd_nc : (W.fundamentalPeriod : ℤ) ∣ ((n * W.c : ℕ) : ℤ) := by
      rw [Finset.sum_add_distrib, hbridge_sum, zero_add, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hdvd_sum
      simpa [Nat.cast_mul] using hdvd_sum
    exact hndvd ((W.coprime_period_c_of_reduced hred).dvd_of_dvd_mul_right
      (Int.ofNat_dvd.mp hdvd_nc))
  · rfl

/-- For a reduced walk of fundamental period `p`, `b_n^{>h} = 0` whenever `p ∤ n`. -/
theorem DirectedWalk.bridgeExceedingCount_eq_zero_of_not_dvd (W : DirectedWalk)
    (hred : W.IsReduced) (h : ℝ) {n : ℕ} (hndvd : ¬ W.fundamentalPeriod ∣ n) :
    W.bridgeExceedingCount h n = 0 := by
  have hle := W.bridgeExceedingCount_le_unbounded h n
  rw [W.unboundedBridgeCount_eq_zero_of_not_dvd hred hndvd] at hle
  exact le_antisymm hle (W.bridgeExceedingCount_nonneg h n)

/-! ### 6. Lemma 5 (`lem:pdomin`) — Periodic Root Domination Along Rays -/

private lemma DirectedWalk.strictMonoOn_mul_derivPReal (W : DirectedWalk) :
    StrictMonoOn (fun t : ℝ => t * W.derivPReal t) (Set.Ioi 0) := by
  have hhas : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ => x * W.derivPReal x) (W.derivPReal t + t * W.deriv2PReal t) t := by
    intro t ht
    simpa [one_mul] using (hasDerivAt_id t).fun_mul (W.hasDerivAt_derivPReal (ne_of_gt ht))
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun t ht => (hhas t ht).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Ioi] at ht; rw [(hhas t ht).deriv]
  exact W.derivPReal_add_mul_deriv2PReal_pos ht

private lemma DirectedWalk.strictAntiOn_evalPReal_Ioc (W : DirectedWalk) {τ : ℝ} (hτ : 0 < τ)
    (hcrit : W.derivPReal τ = 0) : StrictAntiOn W.evalPReal (Set.Ioc 0 τ) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 τ)
    (fun t ht => (W.hasDerivAt_evalPReal (ne_of_gt ht.1)).continuousAt.continuousWithinAt)
    fun t ht => ?_
  rw [interior_Ioc] at ht; rw [(W.hasDerivAt_evalPReal (ne_of_gt ht.1)).deriv]
  have hlt := W.strictMonoOn_mul_derivPReal ht.1 hτ ht.2
  dsimp only at hlt; rw [hcrit, mul_zero] at hlt
  exact neg_of_mul_neg_right hlt (le_of_lt ht.1)

private lemma DirectedWalk.strictMonoOn_evalPReal_Ici (W : DirectedWalk) {τ : ℝ} (hτ : 0 < τ)
    (hcrit : W.derivPReal τ = 0) : StrictMonoOn W.evalPReal (Set.Ici τ) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici τ)
    (fun t ht => (W.hasDerivAt_evalPReal (ne_of_gt (lt_of_lt_of_le hτ ht))).continuousAt
      |>.continuousWithinAt) fun t ht => ?_
  rw [interior_Ici] at ht; have ht_pos : 0 < t := lt_trans hτ ht
  rw [(W.hasDerivAt_evalPReal (ne_of_gt ht_pos)).deriv]
  have hlt := W.strictMonoOn_mul_derivPReal hτ ht_pos ht
  dsimp only at hlt; rw [hcrit, mul_zero] at hlt
  exact pos_of_mul_pos_right hlt (le_of_lt ht_pos)

/-- Lemma 5 (`lem:pdomin`, `rhbridge.tex:2048–2065`): strict root domination along each periodic
ray `z = x κ_ℓ^c` (`0 < x < 1/P(τ)`). The rotated real small and large roots `u_{1,ℓ} = κ_ℓ u₁`
and `v_{1,ℓ} = κ_ℓ v₁` solve `1 - z P(u) = 0`, and every other nonzero root `u` satisfies
`‖u‖ < u₁` (if `‖u‖ ≤ τ`) or `v₁ < ‖u‖` (if `τ ≤ ‖u‖`). -/
theorem lemma_pdomin (W : DirectedWalk) (hred : W.IsReduced) {τ x u₁ v₁ : ℝ}
    (hτ : 0 < τ) (hcrit : W.derivPReal τ = 0)
    (hx_pos : 0 < x)
    (hu₁_pos : 0 < u₁) (hu₁_lt : u₁ < τ) (hv₁_gt : τ < v₁)
    (hu₁_root : 1 - x * W.evalPReal u₁ = 0) (hv₁_root : 1 - x * W.evalPReal v₁ = 0)
    (ℓ : ℤ) :
    let p := W.fundamentalPeriod
    let z : ℂ := (x : ℂ) * (periodRoot p ℓ) ^ W.c
    let u₁_ℓ : ℂ := periodRoot p ℓ * (u₁ : ℂ)
    let v₁_ℓ : ℂ := periodRoot p ℓ * (v₁ : ℂ)
    (1 - z * W.evalP u₁_ℓ = 0) ∧ (1 - z * W.evalP v₁_ℓ = 0) ∧
    (∀ u : ℂ, u ≠ 0 → 1 - z * W.evalP u = 0 →
      (‖u‖ ≤ τ → u ≠ u₁_ℓ → ‖u‖ < u₁) ∧
      (τ ≤ ‖u‖ → u ≠ v₁_ℓ → v₁ < ‖u‖)) := by
  set p := W.fundamentalPeriod; have hp_pos : 0 < p := W.fundamentalPeriod_pos
  have hper : W.AdmitsPeriod p := W.admitsPeriod_fundamentalPeriod
  set κ : ℂ := periodRoot p ℓ; have hκ_ne : κ ≠ 0 := periodRoot_ne_zero p ℓ
  set z : ℂ := (x : ℂ) * κ ^ W.c
  have hcancel_c : κ ^ W.c * κ ^ (-(W.c : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hκ_ne, add_neg_cancel, zpow_zero]
  have hz_mul : ∀ y : ℂ, z * (κ ^ (-(W.c : ℤ)) * y) = (x : ℂ) * y := fun y => by
    calc z * (κ ^ (-(W.c : ℤ)) * y) = (x : ℂ) * (κ ^ W.c * κ ^ (-(W.c : ℤ))) * y := by
          simp only [z]; ring
      _ = (x : ℂ) * y := by rw [hcancel_c, mul_one]
  have hroot_rot : ∀ r : ℝ, 1 - x * W.evalPReal r = 0 →
      1 - z * W.evalP (κ * (r : ℂ)) = 0 := fun r hroot => by
    rw [W.evalP_mul_periodRoot hper ℓ (r : ℂ), W.evalP_ofReal, hz_mul]
    exact_mod_cast hroot
  have hanti := W.strictAntiOn_evalPReal_Ioc hτ hcrit
  have hmono := W.strictMonoOn_evalPReal_Ici hτ hcrit
  have hPu₁ : W.evalPReal u₁ = x⁻¹ := eq_inv_of_mul_eq_one_right (by linarith)
  have hPv₁ : W.evalPReal v₁ = x⁻¹ := eq_inv_of_mul_eq_one_right (by linarith)
  refine ⟨hroot_rot u₁ hu₁_root, hroot_rot v₁ hv₁_root, ?_⟩
  intro u hu hzu
  set w : ℂ := κ⁻¹ * u
  have hu_eq : u = κ * w := by simp [w, mul_inv_cancel_left₀ hκ_ne]
  have hw_ne : w ≠ 0 := mul_ne_zero (inv_ne_zero hκ_ne) hu
  set rw_norm : ℝ := ‖w‖
  have hw_norm_eq : rw_norm = ‖u‖ := by
    simp only [rw_norm, w, κ, norm_mul, norm_inv, norm_periodRoot, inv_one, one_mul]
  have hrw_pos : 0 < rw_norm := norm_pos_iff.mpr hw_ne
  have hPw_eq : W.evalP w = ((x⁻¹ : ℝ) : ℂ) := by
    rw [hu_eq, W.evalP_mul_periodRoot hper ℓ w, hz_mul] at hzu
    simpa using eq_inv_of_mul_eq_one_right (sub_eq_zero.mp hzu).symm
  have hnorm_Pw : ‖W.evalP w‖ = x⁻¹ := by
    rw [hPw_eq, Complex.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hx_pos))]
  set t : ℝ := (p : ℝ) * Complex.arg w / (2 * Real.pi)
  have hw_polar :
      w = (rw_norm : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / (p : ℂ)) := by
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) / (p : ℂ) =
        (Complex.arg w : ℂ) * Complex.I := by
      have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos)
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      simp only [t]; push_cast; field_simp [hp_ne, hpi_ne]
    rw [harg]; exact (Complex.norm_mul_exp_arg_mul_I w).symm
  by_cases ht_int : ∃ m : ℤ, t = (m : ℝ)
  · rcases ht_int with ⟨m, hm⟩
    have hw_rot : w = periodRoot p m * (rw_norm : ℂ) := by
      rw [hw_polar, hm, Complex.ofReal_intCast, periodRoot_def, mul_comm]
    have hPw_rot : W.evalP w = (periodRoot p m) ^ (-(W.c : ℤ)) * (W.evalPReal rw_norm : ℂ) := by
      rw [hw_rot, W.evalP_mul_periodRoot hper m (rw_norm : ℂ), W.evalP_ofReal]
    have hPnorm_eq : W.evalPReal rw_norm = x⁻¹ := by
      have h1 : ‖W.evalP w‖ = W.evalPReal rw_norm := by
        rw [hPw_rot, norm_mul, norm_zpow, norm_periodRoot, one_zpow, one_mul,
          Complex.norm_of_nonneg (le_of_lt (W.evalPReal_pos hrw_pos))]
      linarith
    have hrot_one : (periodRoot p m) ^ (-(W.c : ℤ)) = 1 := by
      have h1 : (periodRoot p m) ^ (-(W.c : ℤ)) * ((x⁻¹ : ℝ) : ℂ) = 1 * ((x⁻¹ : ℝ) : ℂ) := by
        calc (periodRoot p m) ^ (-(W.c : ℤ)) * ((x⁻¹ : ℝ) : ℂ)
            = (periodRoot p m) ^ (-(W.c : ℤ)) * (W.evalPReal rw_norm : ℂ) := by rw [hPnorm_eq]
          _ = W.evalP w := hPw_rot.symm
          _ = 1 * ((x⁻¹ : ℝ) : ℂ) := by rw [one_mul, hPw_eq]
      exact mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt hx_pos))) h1
    rw [periodRoot_zpow, periodRoot_eq_one_iff hp_pos, neg_mul] at hrot_one
    have hcm_dvd : p ∣ W.c * m.natAbs := by
      simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp (dvd_neg.mp hrot_one)
    have hpm_one : periodRoot p m = 1 := (periodRoot_eq_one_iff hp_pos m).mpr
      (Int.ofNat_dvd_left.mpr ((W.coprime_period_c_of_reduced hred).dvd_of_dvd_mul_left hcm_dvd))
    have hw_real : w = (rw_norm : ℂ) := by rw [hw_rot, hpm_one, one_mul]
    constructor
    · intro hle hne
      have hEq := hanti.injOn ⟨hrw_pos, hw_norm_eq.symm ▸ hle⟩ ⟨hu₁_pos, le_of_lt hu₁_lt⟩
        (by rw [hPnorm_eq, hPu₁])
      exact absurd (by rw [hu_eq, hw_real, hEq]) hne
    · intro hge hne
      have hEq := hmono.injOn (hw_norm_eq.symm ▸ hge) (le_of_lt hv₁_gt)
        (by rw [hPnorm_eq, hPv₁])
      exact absurd (by rw [hu_eq, hw_real, hEq]) hne
  · push Not at ht_int
    have hstrict : x⁻¹ < W.evalPReal rw_norm := by
      rw [← hnorm_Pw, hw_polar]; exact lemma_Pchi_repaired W hrw_pos ht_int
    constructor
    · intro hle _
      rw [← hw_norm_eq]; by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · rw [← heq, hPu₁] at hstrict; exact lt_irrefl _ hstrict
      · linarith [hanti ⟨hu₁_pos, le_of_lt hu₁_lt⟩ ⟨hrw_pos, hw_norm_eq.symm ▸ hle⟩ hgt]
    · intro hge _
      rw [← hw_norm_eq]; by_contra hle'; push Not at hle'
      rcases eq_or_lt_of_le hle' with heq | hlt
      · rw [heq, hPv₁] at hstrict; exact lt_irrefl _ hstrict
      · linarith [hmono (hw_norm_eq.symm ▸ hge) (le_of_lt hv₁_gt) hlt]

end

end Papers.arxiv_2506_02982
