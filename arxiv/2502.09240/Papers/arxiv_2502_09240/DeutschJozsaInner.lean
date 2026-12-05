module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stacey Jeffery, "Composing Quantum
   Algorithms", arXiv:2502.09240, https://arxiv.org/abs/2502.09240, DOI:
   https://doi.org/10.1145/3710795.3710801. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.DeutschJozsa
public import CslibFrontier.Computability.QueryComplexity.Randomized.ZeroError
public import CslibFrontier.Foundations.Data.BitString.Balanced

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Outer Deutsch–Jozsa Problem `g` and Inner Las Vegas Problem `h` (Section 3)

This module formalizes the two building-block promise problems `g` and `h` in Section 3 of
Stacey Jeffery, *"Composing Quantum Algorithms"* (`arXiv:2502.09240`):

- **Outer Deutsch–Jozsa promise problem `g`** (`main.tex:327-339`):
  - Exact 1-query quantum algorithm via the unitary Quantum Fourier Transform on `ℂ^m` for
    **every even `m ≥ 2`** (`deutschJozsaQFT_exact`), plus direct recall of
    `Cslib.Quantum.deutschJozsa_separation` for `m = 2^n` (`deutschJozsa_powerOfTwo_separation`).
  - Exact classical zero-error and deterministic complexity `R₀(g) = D(g) = m / 2 + 1`
    (`zeroError_deutschJozsa_lower`, `deutschJozsa_upper`).
- **Inner promise problem `h`** (`main.tex:342-359`):
  - Zero-error Las Vegas randomized decision tree `innerLasVegas m` querying uniformly permuted
    coordinate pairs `(x^L_j, x^R_j)`: zero error (`innerLasVegas_zeroError`), worst-case depth
    `≤ m + 2` (`innerLasVegas_worstCost_le`), expected query complexity `≤ 4` (and `< 4` for even
    `m ≥ 2`, `innerLasVegas_expectedCost_lt_four`), and exact worst-case probability
    `Nat.choose m (m / 2)⁻¹` when the nonzero half has weight `m / 2`
    (`innerLasVegas_worstPairSteps_prob`).
-/

public section

namespace Papers.arxiv_2502_09240

open Complex Cslib Finset
open scoped BigOperators

/-! ### Part 1: Outer Deutsch–Jozsa problem `g` and QFT algorithm for every even `m ≥ 2` -/

/-- The promise domain of the outer Deutsch–Jozsa function `g` on `{0, 1}^m`: either `|x| = 0`
(constant `0^m`, accepting) or `|x| = m / 2` (balanced, rejecting) (`main.tex:327-331`). -/
def IsDJInput (m : ℕ) (x : Fin m → Bool) : Prop :=
  BitString.weight x = 0 ∨ BitString.weight x = m / 2

/-- The `m`-th root-of-unity Fourier phase `exp(2 π i a / m)`. -/
private noncomputable def qftPhase (m : ℕ) (a : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (m : ℂ))

private theorem qftPhase_zero (m : ℕ) : qftPhase m 0 = 1 := by
  simp [qftPhase]

private theorem qftPhase_add (m : ℕ) (a b : ℤ) :
    qftPhase m (a + b) = qftPhase m a * qftPhase m b := by
  simp only [qftPhase, Int.cast_add, mul_add, add_div, Complex.exp_add]

private theorem qftPhase_conj (m : ℕ) (a : ℤ) :
    starRingEnd ℂ (qftPhase m a) = qftPhase m (-a) := by
  simp only [qftPhase, ← Complex.exp_conj, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, map_intCast, map_natCast, Int.cast_neg]
  congr 1
  ring

private theorem qftPhase_pow (m : ℕ) (a : ℤ) (n : ℕ) :
    (qftPhase m a) ^ n = qftPhase m (n * a) := by
  induction n with
  | zero => simp [qftPhase_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← qftPhase_add]
    congr 1
    push_cast
    ring

private theorem qftPhase_mul_self (m : ℕ) (hm : 0 < m) (a : ℤ) :
    qftPhase m ((m : ℤ) * a) = 1 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [qftPhase, Int.cast_mul, Int.cast_natCast]
  have heq : 2 * ↑Real.pi * Complex.I * (↑m * ↑a) / ↑m = ↑a * (2 * ↑Real.pi * Complex.I) := by
    field_simp
  rw [heq]
  exact Complex.exp_int_mul_two_pi_mul_I a

private theorem qftPhase_ne_one_of_ne {m : ℕ} (hm : 0 < m) {k l : Fin m} (hkl : k ≠ l) :
    qftPhase m ((k.val : ℤ) - (l.val : ℤ)) ≠ 1 := by
  intro heq
  rw [qftPhase, Complex.exp_eq_one_iff] at heq
  obtain ⟨n, hn⟩ := heq
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : (2 * ↑Real.pi * Complex.I) * (((k.val : ℤ) - (l.val : ℤ) : ℤ) : ℂ) =
      (2 * ↑Real.pi * Complex.I) * ((n * (m : ℤ) : ℤ) : ℂ) := by
    have hmul := congrArg (· * (m : ℂ)) hn
    simp only [div_mul_cancel₀ _ hm0] at hmul
    push_cast at hmul ⊢
    linear_combination hmul
  have h2 : (((k.val : ℤ) - (l.val : ℤ) : ℤ) : ℂ) = ((n * (m : ℤ) : ℤ) : ℂ) :=
    mul_left_cancel₀ hpi h1
  have h3 : (k.val : ℤ) - (l.val : ℤ) = n * (m : ℤ) := Int.cast_injective h2
  have hk : (k.val : ℤ) < m := Int.ofNat_lt.mpr k.isLt
  have hl : (l.val : ℤ) < m := Int.ofNat_lt.mpr l.isLt
  have hne : (k.val : ℤ) - (l.val : ℤ) ≠ 0 := by
    intro h0
    apply hkl
    exact Fin.ext (by omega)
  have hlt : |(k.val : ℤ) - (l.val : ℤ)| < (m : ℤ) := by
    rw [abs_lt]; omega
  have hge : (m : ℤ) ≤ |n * (m : ℤ)| := by
    have hn0 : n ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h3; exact hne h3
    have hmpos : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
    rw [abs_mul, abs_of_pos hmpos]
    have hn1 : 1 ≤ |n| := Int.one_le_abs hn0
    nlinarith
  rw [h3] at hlt
  omega

private theorem sum_qftPhase_orthog {m : ℕ} (hm : 0 < m) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (k l : Fin m) :
    ∑ j : Fin m, qftPhase m (s * (j.val : ℤ) * (k.val : ℤ)) *
      starRingEnd ℂ (qftPhase m (s * (j.val : ℤ) * (l.val : ℤ))) =
      if k = l then (m : ℂ) else 0 := by
  have hterm : ∀ j : Fin m,
      qftPhase m (s * (j.val : ℤ) * (k.val : ℤ)) *
        starRingEnd ℂ (qftPhase m (s * (j.val : ℤ) * (l.val : ℤ))) =
      (qftPhase m (s * ((k.val : ℤ) - (l.val : ℤ)))) ^ j.val := fun j => by
    rw [qftPhase_conj, ← qftPhase_add, qftPhase_pow]
    congr 1
    ring
  simp_rw [hterm]
  by_cases hkl : k = l
  · subst hkl
    simp [qftPhase_zero]
  · simp only [hkl, ↓reduceIte]
    have hr_ne : qftPhase m (s * ((k.val : ℤ) - (l.val : ℤ))) ≠ 1 := by
      rcases hs with rfl | rfl
      · simpa using qftPhase_ne_one_of_ne hm hkl
      · have : -((k.val : ℤ) - (l.val : ℤ)) = (l.val : ℤ) - (k.val : ℤ) := by ring
        simpa [this] using qftPhase_ne_one_of_ne hm (Ne.symm hkl)
    rw [Fin.sum_univ_eq_sum_range (fun j => (qftPhase m (s * ((k.val : ℤ) - (l.val : ℤ)))) ^ j),
      geom_sum_eq hr_ne, qftPhase_pow, qftPhase_mul_self m hm, sub_self, zero_div]

/-- Linear map implementing the signed Quantum Fourier Transform (`s = 1` forward, `s = -1`
inverse) on the query register of `Cslib.Quantum.State m Unit`. -/
private noncomputable def qftLinear (m : ℕ) (s : ℤ) :
    Quantum.State m Unit →ₗ[ℂ] Quantum.State m Unit where
  toFun ψ := WithLp.toLp 2 fun p =>
    ((Real.sqrt m : ℝ) : ℂ)⁻¹ *
      ∑ k : Fin m, qftPhase m (s * (p.1.val : ℤ) * (k.val : ℤ)) * ψ.ofLp (k, p.2.1, p.2.2)
  map_add' ψ φ := by
    ext p
    change ((Real.sqrt m : ℝ) : ℂ)⁻¹ *
        ∑ k : Fin m, qftPhase m (s * (p.1.val : ℤ) * (k.val : ℤ)) *
          (ψ.ofLp (k, p.2.1, p.2.2) + φ.ofLp (k, p.2.1, p.2.2)) =
      ((Real.sqrt m : ℝ) : ℂ)⁻¹ *
        ∑ k : Fin m, qftPhase m (s * (p.1.val : ℤ) * (k.val : ℤ)) * ψ.ofLp (k, p.2.1, p.2.2) +
      ((Real.sqrt m : ℝ) : ℂ)⁻¹ *
        ∑ k : Fin m, qftPhase m (s * (p.1.val : ℤ) * (k.val : ℤ)) * φ.ofLp (k, p.2.1, p.2.2)
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, mul_add]
  map_smul' c ψ := by
    ext p
    change ((Real.sqrt m : ℝ) : ℂ)⁻¹ *
        ∑ k : Fin m, qftPhase m (s * (p.1.val : ℤ) * (k.val : ℤ)) *
          (c * ψ.ofLp (k, p.2.1, p.2.2)) =
      c * (((Real.sqrt m : ℝ) : ℂ)⁻¹ *
        ∑ k : Fin m, qftPhase m (s * (p.1.val : ℤ) * (k.val : ℤ)) * ψ.ofLp (k, p.2.1, p.2.2))
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring

/-- Signed Quantum Fourier Transform as a linear isometry on `Cslib.Quantum.State m Unit`. -/
private noncomputable def qftSignedUnitary (m : ℕ) (hm : 0 < m) (s : ℤ)
    (hs : s = 1 ∨ s = -1) : Quantum.State m Unit →ₗᵢ[ℂ] Quantum.State m Unit where
  toLinearMap := qftLinear m s
  norm_map' ψ := by
    have hsq : ‖qftLinear m s ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hre : ((‖qftLinear m s ψ‖ ^ 2 : ℝ) : ℂ) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        push_cast
        have hnorm_sq : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = z * starRingEnd ℂ z := fun z => by
          rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
        simp_rw [hnorm_sq]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun bw _ => ?_
        have hstep : ∀ j : Fin m,
            (qftLinear m s ψ).ofLp (j, bw) * starRingEnd ℂ ((qftLinear m s ψ).ofLp (j, bw)) =
              ((m : ℂ)⁻¹) * ∑ k : Fin m, ∑ l : Fin m,
                (qftPhase m (s * (j.val : ℤ) * (k.val : ℤ)) *
                  starRingEnd ℂ (qftPhase m (s * (j.val : ℤ) * (l.val : ℤ)))) *
                (ψ.ofLp (k, bw) * starRingEnd ℂ (ψ.ofLp (l, bw))) := fun j => by
          change (((Real.sqrt m : ℝ) : ℂ)⁻¹ *
              ∑ k : Fin m, qftPhase m (s * (j.val : ℤ) * (k.val : ℤ)) * ψ.ofLp (k, bw)) *
            starRingEnd ℂ (((Real.sqrt m : ℝ) : ℂ)⁻¹ *
              ∑ l : Fin m, qftPhase m (s * (j.val : ℤ) * (l.val : ℤ)) * ψ.ofLp (l, bw)) = _
          rw [map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
          have hinv : (((Real.sqrt m : ℝ) : ℂ)⁻¹) * (((Real.sqrt m : ℝ) : ℂ)⁻¹) = (m : ℂ)⁻¹ := by
            rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hm_pos.le,
              Complex.ofReal_natCast]
          calc
            _ = ((((Real.sqrt m : ℝ) : ℂ)⁻¹) * (((Real.sqrt m : ℝ) : ℂ)⁻¹)) *
                ((∑ k : Fin m, qftPhase m (s * (j.val : ℤ) * (k.val : ℤ)) * ψ.ofLp (k, bw)) *
                 (∑ l : Fin m, starRingEnd ℂ (qftPhase m (s * (j.val : ℤ) * (l.val : ℤ))) *
                   starRingEnd ℂ (ψ.ofLp (l, bw)))) := by
                simp_rw [map_mul]; ring
            _ = (m : ℂ)⁻¹ * _ := by rw [hinv]
            _ = _ := by
                congr 1
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun l _ => by ring
        simp_rw [hstep]
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hswap2 :
            ∑ k : Fin m, ∑ j : Fin m, ∑ l : Fin m,
              (qftPhase m (s * (j.val : ℤ) * (k.val : ℤ)) *
                starRingEnd ℂ (qftPhase m (s * (j.val : ℤ) * (l.val : ℤ)))) *
              (ψ.ofLp (k, bw) * starRingEnd ℂ (ψ.ofLp (l, bw))) =
            ∑ k : Fin m, ∑ l : Fin m,
              (∑ j : Fin m, qftPhase m (s * (j.val : ℤ) * (k.val : ℤ)) *
                starRingEnd ℂ (qftPhase m (s * (j.val : ℤ) * (l.val : ℤ)))) *
              (ψ.ofLp (k, bw) * starRingEnd ℂ (ψ.ofLp (l, bw))) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm
        rw [hswap2]
        simp_rw [sum_qftPhase_orthog hm s hs]
        have hdiag :
            ∑ k : Fin m, ∑ l : Fin m,
              (if k = l then (m : ℂ) else 0) *
                (ψ.ofLp (k, bw) * starRingEnd ℂ (ψ.ofLp (l, bw))) =
            (m : ℂ) * ∑ k : Fin m, ψ.ofLp (k, bw) * starRingEnd ℂ (ψ.ofLp (k, bw)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single k (fun l _ hne => by simp [Ne.symm hne]) (by simp)]
          simp
        rw [hdiag, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_mul]
      exact Complex.ofReal_injective hre
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The forward Quantum Fourier Transform on `Cslib.Quantum.State m Unit` (`main.tex:334`). -/
noncomputable def qftUnitary (m : ℕ) (hm : 0 < m) :
    Quantum.State m Unit →ₗᵢ[ℂ] Quantum.State m Unit :=
  qftSignedUnitary m hm 1 (Or.inl rfl)

/-- The inverse Quantum Fourier Transform on `Cslib.Quantum.State m Unit` (`main.tex:334`). -/
noncomputable def qftInvUnitary (m : ℕ) (hm : 0 < m) :
    Quantum.State m Unit →ₗᵢ[ℂ] Quantum.State m Unit :=
  qftSignedUnitary m hm (-1) (Or.inr rfl)

/-- The 1-query QFT Deutsch–Jozsa quantum algorithm on `Fin m` (`main.tex:334-339`). -/
noncomputable def deutschJozsaQFT (m : ℕ) (hm : 0 < m) :
    ℕ → Quantum.State m Unit →ₗᵢ[ℂ] Quantum.State m Unit
  | 0 => qftUnitary m hm
  | 1 => qftInvUnitary m hm
  | _ + 2 => LinearIsometry.id

/-- The initial state `|0, true, ()⟩` of the QFT Deutsch–Jozsa algorithm. -/
noncomputable def deutschJozsaQFTInit (m : ℕ) (hm : 0 < m) : Quantum.State m Unit :=
  EuclideanSpace.single (⟨0, hm⟩, true, ()) (1 : ℂ)

/-- The initial state of `deutschJozsaQFT` has unit norm. -/
theorem norm_deutschJozsaQFTInit (m : ℕ) (hm : 0 < m) :
    ‖deutschJozsaQFTInit m hm‖ = 1 := by
  simp [deutschJozsaQFTInit]

/-- After 1 query, the probability of measuring `0` in `deutschJozsaQFT` is
`((1 / m) ∑_i (-1)^{x_i})²` (`main.tex:334`, footnote). -/
theorem regProb_deutschJozsaQFT (m : ℕ) (hm : 0 < m) (x : Fin m → Bool) :
    Quantum.regProb (Quantum.run (deutschJozsaQFT m hm) (deutschJozsaQFTInit m hm) x 1) ⟨0, hm⟩ =
      ((m : ℝ)⁻¹ * ∑ i : Fin m, BitString.signVal (x i)) ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h0 : ∀ (k : Fin m) (b : Bool),
      (Quantum.run (deutschJozsaQFT m hm) (deutschJozsaQFTInit m hm) x 0).ofLp (k, b, ()) =
        if b then ((Real.sqrt m : ℝ) : ℂ)⁻¹ else 0 := fun k b => by
    change ((Real.sqrt m : ℝ) : ℂ)⁻¹ *
      ∑ l : Fin m, qftPhase m (1 * (k.val : ℤ) * (l.val : ℤ)) *
        (EuclideanSpace.single (⟨0, hm⟩, true, ()) (1 : ℂ)).ofLp (l, b, ()) = _
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · simp only [Int.ofNat_zero, mul_zero, qftPhase_zero, one_mul, EuclideanSpace.single]
      cases b <;> simp
    · intro l _ hne
      have hpair : (l, b, ()) ≠ (⟨0, hm⟩, true, ()) := fun h => hne (congrArg Prod.fst h)
      simp [EuclideanSpace.single, hpair]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 : ∀ (b : Bool),
      (Quantum.run (deutschJozsaQFT m hm) (deutschJozsaQFTInit m hm) x 1).ofLp (⟨0, hm⟩, b, ()) =
        if b then (((m : ℝ)⁻¹ * ∑ k : Fin m, BitString.signVal (x k) : ℝ) : ℂ) else 0 := fun b => by
    change ((Real.sqrt m : ℝ) : ℂ)⁻¹ *
      ∑ k : Fin m, qftPhase m (-1 * ((⟨0, hm⟩ : Fin m).val : ℤ) * (k.val : ℤ)) *
        ((if b && x k then (-1 : ℂ) else 1) *
          (Quantum.run (deutschJozsaQFT m hm) (deutschJozsaQFTInit m hm) x 0).ofLp (k, b, ())) = _
    dsimp only
    simp_rw [Int.ofNat_zero, mul_zero, zero_mul, qftPhase_zero, one_mul, h0]
    cases b
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    · simp only [↓reduceIte, Bool.true_and]
      rw [← Finset.sum_mul, mul_comm _ (((Real.sqrt m : ℝ) : ℂ)⁻¹), ← mul_assoc]
      have hinv : (((Real.sqrt m : ℝ) : ℂ)⁻¹) * (((Real.sqrt m : ℝ) : ℂ)⁻¹) =
          ((m : ℝ) : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hm_pos.le]
      rw [hinv, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      cases x k <;> simp [BitString.signVal]
  rw [Quantum.regProb_eq_sum, Fintype.sum_prod_type]
  simp only [Fintype.univ_bool, Fintype.univ_unit, Finset.sum_singleton, Finset.mem_singleton,
    Bool.true_eq_false, not_false_eq_true, Finset.sum_insert, h1, ↓reduceIte, Bool.false_eq_true,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, zero_pow, add_zero, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]

/-- **Exact 1-query quantum algorithm for `g`** (`main.tex:332-339`): for every even `m ≥ 2`,
`deutschJozsaQFT` makes 1 query and outputs `1` with probability `1` when `|x| = 0` and probability
`0` when `|x| = m / 2` (`Q_E(g) = Q_0(g) = 1`). -/
theorem deutschJozsaQFT_exact {m : ℕ} (hm : 0 < m) (heven : Even m) :
    ‖deutschJozsaQFTInit m hm‖ = 1 ∧
    (∀ x : Fin m → Bool, BitString.weight x = 0 →
      Quantum.regProb (Quantum.run (deutschJozsaQFT m hm) (deutschJozsaQFTInit m hm) x 1)
        ⟨0, hm⟩ = 1) ∧
    (∀ x : Fin m → Bool, BitString.weight x = m / 2 →
      Quantum.regProb (Quantum.run (deutschJozsaQFT m hm) (deutschJozsaQFTInit m hm) x 1)
        ⟨0, hm⟩ = 0) := by
  refine ⟨norm_deutschJozsaQFTInit m hm, fun x hx => ?_, fun x hx => ?_⟩
  · rw [regProb_deutschJozsaQFT, BitString.sum_signVal_eq_card_sub_two_mul_weight, hx,
      Fintype.card_fin]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp
    norm_num
  · have hbal : BitString.IsBalanced x := by
      rw [BitString.isBalanced_iff, Fintype.card_fin, hx]
      obtain ⟨k, rfl⟩ := heven
      omega
    rw [regProb_deutschJozsaQFT, hbal.sum_signVal_eq_zero]
    simp

/-- Direct recall of the power-of-two Deutsch–Jozsa separation from
`Cslib.Quantum.deutschJozsa_separation`. -/
theorem deutschJozsa_powerOfTwo_separation {N : ℕ} {K : Type*} [Fintype K] [DecidableEq K]
    (e : Fin N ≃ (K → Bool)) (hK : 0 < Fintype.card K) :
    ‖Quantum.bernsteinVaziraniInit e‖ = 1 ∧
    (∀ F : (Fin N → Bool) → Bool, QueryComplexity.SolvesDeutschJozsa F →
      ∀ x, (∃ c, x = fun _ => c) ∨ BitString.IsBalanced x →
        Quantum.regProb (Quantum.run (Quantum.bernsteinVazirani e)
          (Quantum.bernsteinVaziraniInit e) x 1) (e.symm 0) = BitString.bitVal ℝ (F x)) ∧
    ∀ F : (Fin N → Bool) → Bool, QueryComplexity.SolvesDeutschJozsa F →
      2 ^ (Fintype.card K - 1) + 1 ≤ DecisionTree.complexity F :=
  Quantum.deutschJozsa_separation e hK

/-- **Classical zero-error lower bound for `g`** (`main.tex:332`): every zero-error randomized
decision tree deciding `g` on the promise domain `IsDJInput m` has expected query cost at least
`m / 2 + 1` on the all-zeros input (`R₀(g) ≥ m / 2 + 1`). -/
theorem zeroError_deutschJozsa_lower {m : ℕ} (heven : Even m)
    (μ : RandomizedDecisionTree (Fin m) Bool)
    (hconst : ∀ t ∈ μ.weights.support, t.eval (fun _ => false) = true)
    (hbal : ∀ t ∈ μ.weights.support, ∀ x, BitString.weight x = m / 2 → t.eval x = false) :
    ((m : ℝ) / 2 + 1) ≤ μ.expectedCost (fun _ => false) := by
  have hcast_half : ((m / 2 : ℕ) : ℝ) = (m : ℝ) / 2 := by
    obtain ⟨k, rfl⟩ := heven
    have hdiv : (k + k) / 2 = k := by omega
    rw [hdiv]
    push_cast
    ring
  have htree : ∀ t ∈ μ.weights.support, ((m : ℝ) / 2 + 1) ≤ (t.cost (fun _ => false) : ℝ) := by
    intro t ht
    have hq : m / 2 + 1 ≤ (t.queries (fun _ => false)).card := by
      by_contra hlt
      push Not at hlt
      set Q := t.queries (fun _ => false)
      have hcard : m / 2 ≤ Qᶜ.card := by
        rw [Finset.card_compl, Fintype.card_fin]
        obtain ⟨k, rfl⟩ := heven
        omega
      obtain ⟨A, hAQ, hAcard⟩ := Finset.exists_subset_card_eq hcard
      let x : Fin m → Bool := fun i => decide (i ∈ A)
      have hx_wt : BitString.weight x = m / 2 := by
        simpa [x, BitString.weight] using hAcard
      have hagree : ∀ i ∈ Q, x i = false := fun i hi => by
        have hiA : i ∉ A := fun h => (Finset.mem_compl.mp (hAQ h)) hi
        simp [x, hiA]
      have heval : t.eval x = t.eval (fun _ => false) :=
        DecisionTree.eval_eq_of_forall_mem_queries t hagree
      rw [hconst t ht] at heval
      have := hbal t ht x hx_wt
      simp [this] at heval
    have hnat : m / 2 + 1 ≤ t.cost (fun _ => false) := hq.trans (t.card_queries_le_cost _)
    have hreal : ((m / 2 + 1 : ℕ) : ℝ) ≤ (t.cost (fun _ => false) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hreal
    linarith
  have hμ1 : ∑ t ∈ μ.weights.support, μ.weights t = 1 := μ.total
  rw [RandomizedDecisionTree.expectedCost_eq_sum, Finsupp.sum]
  calc
    ((m : ℝ) / 2 + 1) = (∑ t ∈ μ.weights.support, μ.weights t) * ((m : ℝ) / 2 + 1) := by
      rw [hμ1, one_mul]
    _ = ∑ t ∈ μ.weights.support, μ.weights t * ((m : ℝ) / 2 + 1) := Finset.sum_mul _ _ _
    _ ≤ ∑ t ∈ μ.weights.support, μ.weights t * (t.cost (fun _ => false) : ℝ) :=
      Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (htree t ht) (μ.weights_nonneg t)

/-- Deterministic tree querying the indices in `l` and returning `true` iff all are `false`. -/
def allZeroPrefixTree {m : ℕ} : List (Fin m) → DecisionTree (Fin m) Bool
  | [] => .leaf true
  | i :: l => .node i (allZeroPrefixTree l) (.leaf false)

private theorem eval_allZeroPrefixTree {m : ℕ} (l : List (Fin m)) (x : Fin m → Bool) :
    (allZeroPrefixTree l).eval x = decide (∀ i ∈ l, x i = false) := by
  induction l with
  | nil => simp [allZeroPrefixTree]
  | cons i l ih =>
    simp only [allZeroPrefixTree, DecisionTree.eval_node, List.mem_cons, forall_eq_or_imp]
    cases hx : x i <;> simp [ih]

private theorem depth_allZeroPrefixTree_le {m : ℕ} (l : List (Fin m)) :
    (allZeroPrefixTree l).depth ≤ l.length := by
  induction l with
  | nil => simp [allZeroPrefixTree]
  | cons i l ih =>
    simp only [allZeroPrefixTree, DecisionTree.depth_node, DecisionTree.depth_leaf,
      List.length_cons]
    omega

/-- **Classical zero-error upper bound for `g`** (`main.tex:332`): for even `m ≥ 2`, querying
`m / 2 + 1` distinct coordinates solves `g` with zero error (`R₀(g) ≤ D(g) ≤ m / 2 + 1`). -/
theorem deutschJozsa_upper {m : ℕ} (hm : 0 < m) (heven : Even m) :
    ∃ t : DecisionTree (Fin m) Bool,
      t.depth ≤ m / 2 + 1 ∧
      t.eval (fun _ => false) = true ∧
      ∀ x : Fin m → Bool, BitString.weight x = m / 2 → t.eval x = false := by
  have hlt : m / 2 + 1 ≤ m := by
    obtain ⟨k, rfl⟩ := heven; omega
  let l : List (Fin m) := List.ofFn fun i : Fin (m / 2 + 1) => ⟨i.val, lt_of_lt_of_le i.isLt hlt⟩
  refine ⟨allZeroPrefixTree l, ?_, ?_, ?_⟩
  · exact (depth_allZeroPrefixTree_le l).trans (by simp [l])
  · rw [eval_allZeroPrefixTree]; simp
  · intro x hx
    rw [eval_allZeroPrefixTree, decide_eq_false_iff_not]
    intro hall
    have hcard_l : l.toFinset.card = m / 2 + 1 := by
      have hinj : Function.Injective (fun i : Fin (m / 2 + 1) =>
          (⟨i.val, lt_of_lt_of_le i.isLt hlt⟩ : Fin m)) := fun a b h =>
        Fin.ext (by simpa using congrArg Fin.val h)
      have hnodup : l.Nodup := List.nodup_ofFn.mpr hinj
      rw [List.toFinset_card_of_nodup hnodup]
      simp [l]
    have hsub : l.toFinset ⊆ Finset.univ.filter (fun i : Fin m => x i = false) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hall i (List.mem_toFinset.mp hi)
    have hfalse_card : (Finset.univ.filter (fun i : Fin m => x i = false)).card = m - m / 2 := by
      have hcompl : (Finset.univ.filter (fun i : Fin m => x i = false)) =
          (Finset.univ.filter (fun i : Fin m => x i = true))ᶜ := by
        ext i; simp
      rw [hcompl, Finset.card_compl, Fintype.card_fin]
      change m - BitString.weight x = m - m / 2
      rw [hx]
    have hle := (Finset.card_le_card hsub).trans_eq hfalse_card
    rw [hcard_l] at hle
    obtain ⟨k, rfl⟩ := heven
    omega

/-! ### Part 2: Inner promise problem `h` and Las Vegas algorithm (`main.tex:342-359`) -/

/-- The `1`-inputs of `h`: left half is `0^m` and right half has Hamming weight at least `m / 2`
(`main.tex:344`). -/
def IsInnerOne (m : ℕ) (x : Fin 2 × Fin m → Bool) : Prop :=
  (∀ j : Fin m, x (0, j) = false) ∧ m / 2 ≤ BitString.weight (fun j => x (1, j))

/-- Characterization of `IsInnerOne`. -/
theorem isInnerOne_iff {m : ℕ} {x : Fin 2 × Fin m → Bool} :
    IsInnerOne m x ↔
      (∀ j : Fin m, x (0, j) = false) ∧ m / 2 ≤ BitString.weight (fun j => x (1, j)) :=
  Iff.rfl

/-- The `0`-inputs of `h`: right half is `0^m` and left half has Hamming weight at least `m / 2`
(`main.tex:345`). -/
def IsInnerZero (m : ℕ) (x : Fin 2 × Fin m → Bool) : Prop :=
  (∀ j : Fin m, x (1, j) = false) ∧ m / 2 ≤ BitString.weight (fun j => x (0, j))

/-- Characterization of `IsInnerZero`. -/
theorem isInnerZero_iff {m : ℕ} {x : Fin 2 × Fin m → Bool} :
    IsInnerZero m x ↔
      (∀ j : Fin m, x (1, j) = false) ∧ m / 2 ≤ BitString.weight (fun j => x (0, j)) :=
  Iff.rfl

/-- Deterministic tree that probes coordinate pairs `(0, j), (1, j)` along a list `l` until a `1`
is observed (`main.tex:347`). -/
def innerPairTree {m : ℕ} : List (Fin m) → DecisionTree (Fin 2 × Fin m) Bool
  | [] => .leaf false
  | j :: js => .node (0, j) (.node (1, j) (innerPairTree js) (.leaf true)) (.leaf false)

/-- Number of coordinate pairs probed by `innerPairTree l` on input `x`. -/
def pairSteps {m : ℕ} : List (Fin m) → (Fin 2 × Fin m → Bool) → ℕ
  | [], _ => 0
  | j :: js, x => if x (0, j) = true ∨ x (1, j) = true then 1 else 1 + pairSteps js x

/-- Set of coordinates `j` where `x (0, j) = true` or `x (1, j) = true`. -/
def activeCoords {m : ℕ} (x : Fin 2 × Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun j => x (0, j) = true ∨ x (1, j) = true

private theorem cost_innerPairTree_le_two_mul_pairSteps {m : ℕ}
    (l : List (Fin m)) (x : Fin 2 × Fin m → Bool) :
    (innerPairTree l).cost x ≤ 2 * pairSteps l x := by
  induction l with
  | nil => simp [innerPairTree, pairSteps]
  | cons j js ih =>
    simp only [innerPairTree, DecisionTree.cost_node, DecisionTree.cost_leaf, pairSteps]
    cases h0 : x (0, j)
    · cases h1 : x (1, j)
      · simp only [Bool.false_eq_true, or_self, ↓reduceIte, Bool.cond_false]
        omega
      · simp
    · simp

private theorem eval_innerPairTree_of_one {m : ℕ} (l : List (Fin m))
    {x : Fin 2 × Fin m → Bool} (hleft : ∀ j, x (0, j) = false)
    (hex : ∃ j ∈ l, x (1, j) = true) :
    (innerPairTree l).eval x = true := by
  induction l with
  | nil => obtain ⟨_, h, _⟩ := hex; simp at h
  | cons j js ih =>
    simp only [innerPairTree, DecisionTree.eval_node, hleft j, Bool.cond_false]
    cases h1 : x (1, j)
    · simp only [Bool.cond_false]
      apply ih
      obtain ⟨j', hj', hxj'⟩ := hex
      rcases List.mem_cons.mp hj' with rfl | hmem
      · simp [h1] at hxj'
      · exact ⟨j', hmem, hxj'⟩
    · simp

private theorem eval_innerPairTree_of_zero {m : ℕ} (l : List (Fin m))
    {x : Fin 2 × Fin m → Bool} (hright : ∀ j, x (1, j) = false) :
    (innerPairTree l).eval x = false := by
  induction l with
  | nil => rfl
  | cons j js ih =>
    simp only [innerPairTree, DecisionTree.eval_node]
    cases h0 : x (0, j)
    · simp [hright j, ih]
    · simp

private theorem pairSteps_ofFn_eq {m : ℕ} (π : Equiv.Perm (Fin m))
    (x : Fin 2 × Fin m → Bool) (hne : (activeCoords x).Nonempty) :
    pairSteps (List.ofFn π) x =
      1 + (Finset.univ.filter fun j : Fin m =>
        j ∉ activeCoords x ∧ ∀ s ∈ activeCoords x, π.symm j < π.symm s).card := by
  have haux : ∀ (l : List (Fin m)), l.Nodup → (∃ s ∈ l, s ∈ activeCoords x) →
      pairSteps l x = 1 + (l.toFinset.filter fun j =>
        j ∉ activeCoords x ∧ ∀ s ∈ activeCoords x, s ∈ l → l.idxOf j < l.idxOf s).card := by
    intro l hnd hex
    induction l with
    | nil => obtain ⟨_, h, _⟩ := hex; simp at h
    | cons a ls ih =>
      obtain ⟨ha_not, hnd_ls⟩ := List.nodup_cons.mp hnd
      by_cases ha : a ∈ activeCoords x
      · have hact : x (0, a) = true ∨ x (1, a) = true := (Finset.mem_filter.mp ha).2
        simp only [pairSteps, hact, ↓reduceIte]
        have hemp : ((a :: ls).toFinset.filter fun j =>
            j ∉ activeCoords x ∧
              ∀ s ∈ activeCoords x, s ∈ a :: ls → (a :: ls).idxOf j < (a :: ls).idxOf s) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro j _ h
          have := h.2 a ha (List.mem_cons_self ..)
          simp at this
        rw [hemp, Finset.card_empty]
      · have hact : ¬ (x (0, a) = true ∨ x (1, a) = true) := fun h =>
          ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hex_ls : ∃ s ∈ ls, s ∈ activeCoords x := by
          obtain ⟨s, hs, hsa⟩ := hex
          rcases List.mem_cons.mp hs with rfl | hmem
          · exact absurd hsa ha
          · exact ⟨s, hmem, hsa⟩
        simp only [pairSteps, hact, ↓reduceIte, ih hnd_ls hex_ls]
        have hset :
            ((a :: ls).toFinset.filter fun j =>
              j ∉ activeCoords x ∧
                ∀ s ∈ activeCoords x, s ∈ a :: ls → (a :: ls).idxOf j < (a :: ls).idxOf s) =
            insert a (ls.toFinset.filter fun j =>
              j ∉ activeCoords x ∧
                ∀ s ∈ activeCoords x, s ∈ ls → ls.idxOf j < ls.idxOf s) := by
          ext j
          simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_insert]
          constructor
          · rintro ⟨hjmem, hjnot, hjlt⟩
            rcases List.mem_cons.mp hjmem with hja | hmem
            · exact Or.inl hja
            · right
              refine ⟨hmem, hjnot, fun s hs hsls => ?_⟩
              have hja : j ≠ a := fun h => ha_not (h ▸ hmem)
              have hsa : s ≠ a := fun h => ha (h ▸ hs)
              have h := hjlt s hs (List.mem_cons_of_mem a hsls)
              simpa [List.idxOf_cons_ne _ hja.symm, List.idxOf_cons_ne _ hsa.symm] using h
          · rintro (hja | ⟨hmem, hjnot, hjlt⟩)
            · subst hja
              refine ⟨List.mem_cons_self .., ha, fun s hs hsls => ?_⟩
              have hsa : s ≠ j := fun h => ha (h ▸ hs)
              simp [List.idxOf_cons_ne _ hsa.symm]
            · refine ⟨List.mem_cons_of_mem a hmem, hjnot, fun s hs hsls => ?_⟩
              rcases List.mem_cons.mp hsls with hsal | hs'
              · exact absurd (hsal ▸ hs) ha
              · have hja : j ≠ a := fun h => ha_not (h ▸ hmem)
                have hsa : s ≠ a := fun h => ha (h ▸ hs)
                simpa [List.idxOf_cons_ne _ hja.symm, List.idxOf_cons_ne _ hsa.symm] using
                  hjlt s hs hs'
        have ha_notin : a ∉ ls.toFinset.filter (fun j =>
            j ∉ activeCoords x ∧
              ∀ s ∈ activeCoords x, s ∈ ls → ls.idxOf j < ls.idxOf s) := by
          simp [ha_not]
        rw [hset, Finset.card_insert_of_notMem ha_notin]
        omega
  have hnd : (List.ofFn π).Nodup := List.nodup_ofFn.mpr π.injective
  have hmem_all : ∀ j : Fin m, j ∈ List.ofFn π := fun j => by
    rw [List.mem_ofFn]
    exact ⟨π.symm j, π.apply_symm_apply j⟩
  have hidx : ∀ j : Fin m, (List.ofFn π).idxOf j = (π.symm j).val := fun j => by
    have hlt : (π.symm j).val < (List.ofFn π).length := by simp
    have hget : (List.ofFn π)[(π.symm j).val]'hlt = j := by simp
    exact List.Nodup.idxOf_getElem hnd (π.symm j).val hlt |>.symm.trans
      (by simp [hget]) |>.symm
  obtain ⟨s₀, hs₀⟩ := hne
  rw [haux (List.ofFn π) hnd ⟨s₀, hmem_all s₀, hs₀⟩]
  congr 2
  ext j
  simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_univ, true_and, hmem_all,
    forall_true_left, hidx, Fin.lt_def]

/-- Symmetry fiber count: for a set `S` and `j ∉ S`, exactly `|Perm (Fin m)| / (|S| + 1)`
permutations place `j` before every element of `S`. -/
private theorem card_perm_before_mul {m : ℕ} (S : Finset (Fin m)) (j : Fin m) (hj : j ∉ S) :
    (S.card + 1) *
      (Finset.univ.filter fun π : Equiv.Perm (Fin m) => ∀ s ∈ S, π.symm j < π.symm s).card =
      Fintype.card (Equiv.Perm (Fin m)) := by
  let T : Finset (Fin m) := insert j S
  have hTcard : T.card = S.card + 1 := Finset.card_insert_of_notMem hj
  let fiber : Fin m → Finset (Equiv.Perm (Fin m)) := fun t =>
    Finset.univ.filter fun π : Equiv.Perm (Fin m) => ∀ u ∈ T, u ≠ t → π.symm t < π.symm u
  have hfib_j :
      fiber j = Finset.univ.filter fun π : Equiv.Perm (Fin m) => ∀ s ∈ S, π.symm j < π.symm s := by
    ext π
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, T, Finset.mem_insert]
    constructor
    · intro h s hs
      exact h s (Or.inr hs) (fun h' => hj (h' ▸ hs))
    · rintro h u (rfl | hu) hne
      · exact absurd rfl hne
      · exact h u hu
  have hsame : ∀ t ∈ T, (fiber t).card = (fiber j).card := fun t ht => by
    refine Finset.card_bij (fun π _ => π.trans (Equiv.swap j t)) ?_ ?_ ?_
    · intro π hπ
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      intro u hu hne
      have hsymm : (π.trans (Equiv.swap j t)).symm = (Equiv.swap j t).trans π.symm := by
        ext a; simp [Equiv.trans_apply]
      rw [hsymm, Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_left]
      have hu' : Equiv.swap j t u ∈ T := by
        by_cases hut : u = t
        · subst hut; simp [T]
        · rw [Equiv.swap_apply_of_ne_of_ne hne hut]; exact hu
      have hne' : Equiv.swap j t u ≠ t := by
        intro h
        apply hne
        have := congrArg (Equiv.swap j t) h
        simpa using this
      exact hπ (Equiv.swap j t u) hu' hne'
    · intro π₁ _ π₂ _ h
      have h' := congrArg (fun σ => σ.trans (Equiv.swap j t)) h
      simpa [Equiv.trans_assoc] using h'
    · intro σ hσ
      refine ⟨σ.trans (Equiv.swap j t), ?_, by ext a; simp⟩
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      intro u hu hne
      have hsymm : (σ.trans (Equiv.swap j t)).symm = (Equiv.swap j t).trans σ.symm := by
        ext a; simp [Equiv.trans_apply]
      rw [hsymm, Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_right]
      have hu' : Equiv.swap j t u ∈ T := by
        by_cases huj : u = j
        · subst huj; simpa using ht
        · rw [Equiv.swap_apply_of_ne_of_ne huj hne]; exact hu
      have hne' : Equiv.swap j t u ≠ j := by
        intro h
        apply hne
        have := congrArg (Equiv.swap j t) h
        simpa using this
      exact hσ (Equiv.swap j t u) hu' hne'
  have hpart : (Finset.univ : Finset (Equiv.Perm (Fin m))) = T.biUnion fiber := by
    ext π
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff]
    obtain ⟨t, htT, hmin⟩ :=
      Finset.exists_min_image T (fun u => π.symm u) (Finset.insert_nonempty j S)
    refine ⟨t, htT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu hne => ?_⟩⟩
    exact lt_of_le_of_ne (hmin u hu) (fun h => hne (π.symm.injective h.symm))
  have hdisj : Set.PairwiseDisjoint (T : Set (Fin m)) fiber := by
    intro t₁ ht₁ t₂ ht₂ hne
    change Disjoint (fiber t₁) (fiber t₂)
    rw [Finset.disjoint_left]
    intro π h1 h2
    have hlt1 := (Finset.mem_filter.mp h1).2 t₂ ht₂ hne.symm
    have hlt2 := (Finset.mem_filter.mp h2).2 t₁ ht₁ hne
    exact lt_asymm hlt1 hlt2
  have hcard_univ : Fintype.card (Equiv.Perm (Fin m)) = ∑ t ∈ T, (fiber t).card := by
    rw [← Finset.card_univ, hpart, Finset.card_biUnion hdisj]
  rw [hcard_univ, Finset.sum_congr rfl hsame, Finset.sum_const, hTcard, smul_eq_mul, hfib_j]

/-- The uniform-permutation Las Vegas randomized decision tree for the inner promise problem `h`
(`main.tex:347-359`). -/
noncomputable def innerLasVegas (m : ℕ) : RandomizedDecisionTree (Fin 2 × Fin m) Bool :=
  RandomizedDecisionTree.uniformMixture fun π : Equiv.Perm (Fin m) =>
    innerPairTree (List.ofFn π)

/-- **Zero-error correctness of `innerLasVegas`** (`main.tex:347-359`): every tree in the support
outputs `true` on `IsInnerOne m` and `false` on `IsInnerZero m`. -/
theorem innerLasVegas_zeroError {m : ℕ} (hm : 2 ≤ m) :
    (∀ t ∈ (innerLasVegas m).weights.support, ∀ x, IsInnerOne m x → t.eval x = true) ∧
    (∀ t ∈ (innerLasVegas m).weights.support, ∀ x, IsInnerZero m x → t.eval x = false) := by
  constructor
  · intro t ht x ⟨hleft, hwt⟩
    obtain ⟨π, rfl⟩ := RandomizedDecisionTree.exists_eq_of_mem_support_uniformMixture ht
    have hpos : 0 < BitString.weight (fun j => x (1, j)) := by omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    have hxj : x (1, j) = true := (Finset.mem_filter.mp hj).2
    exact eval_innerPairTree_of_one _ hleft
      ⟨j, List.mem_ofFn.mpr ⟨π.symm j, π.apply_symm_apply j⟩, hxj⟩
  · intro t ht x ⟨hright, _⟩
    obtain ⟨π, rfl⟩ := RandomizedDecisionTree.exists_eq_of_mem_support_uniformMixture ht
    exact eval_innerPairTree_of_zero _ hright

/-- Every valid input of `h` has at least `m / 2` active coordinate pairs. -/
private theorem half_le_card_activeCoords {m : ℕ} {x : Fin 2 × Fin m → Bool}
    (hx : IsInnerOne m x ∨ IsInnerZero m x) : m / 2 ≤ (activeCoords x).card := by
  rcases hx with ⟨_, hwt⟩ | ⟨_, hwt⟩
  · refine hwt.trans (Finset.card_le_card fun j hj => ?_)
    simp only [activeCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact Or.inr hj
  · refine hwt.trans (Finset.card_le_card fun j hj => ?_)
    simp only [activeCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact Or.inl hj

/-- **Worst-case query bound for `innerLasVegas`** (`main.tex:357`): on every valid input, every
branch makes at most `2 * (m / 2 + 1) = m + 2` queries for even `m ≥ 2`. -/
theorem innerLasVegas_worstCost_le {m : ℕ} (hm : 2 ≤ m) (heven : Even m)
    {t : DecisionTree (Fin 2 × Fin m) Bool} (ht : t ∈ (innerLasVegas m).weights.support)
    {x : Fin 2 × Fin m → Bool} (hx : IsInnerOne m x ∨ IsInnerZero m x) :
    t.cost x ≤ m + 2 := by
  obtain ⟨π, rfl⟩ := RandomizedDecisionTree.exists_eq_of_mem_support_uniformMixture ht
  have hS : m / 2 ≤ (activeCoords x).card := half_le_card_activeCoords hx
  have hne : (activeCoords x).Nonempty := Finset.card_pos.mp (by omega)
  have hsteps := pairSteps_ofFn_eq π x hne
  have hsub : (Finset.univ.filter fun j : Fin m =>
      j ∉ activeCoords x ∧ ∀ s ∈ activeCoords x, π.symm j < π.symm s) ⊆ (activeCoords x)ᶜ := by
    intro j hj; exact Finset.mem_compl.mpr (Finset.mem_filter.mp hj).2.1
  have hle : (Finset.univ.filter fun j : Fin m =>
      j ∉ activeCoords x ∧ ∀ s ∈ activeCoords x, π.symm j < π.symm s).card ≤ m - m / 2 := by
    calc
      _ ≤ (activeCoords x)ᶜ.card := Finset.card_le_card hsub
      _ = m - (activeCoords x).card := by rw [Finset.card_compl, Fintype.card_fin]
      _ ≤ m - m / 2 := Nat.sub_le_sub_left hS m
  have hcost := cost_innerPairTree_le_two_mul_pairSteps (List.ofFn π) x
  obtain ⟨k, rfl⟩ := heven
  omega

/-- Exact upper bound `2 * (m + 1) / (|activeCoords x| + 1)` on the expected query cost of
`innerLasVegas m`. -/
theorem innerLasVegas_expectedCost_le_ratio {m : ℕ} (hm : 2 ≤ m)
    {x : Fin 2 × Fin m → Bool} (hx : IsInnerOne m x ∨ IsInnerZero m x) :
    (innerLasVegas m).expectedCost x ≤
      2 * (((m : ℝ) + 1) / (((activeCoords x).card : ℝ) + 1)) := by
  have hS : m / 2 ≤ (activeCoords x).card := half_le_card_activeCoords hx
  have hne : (activeCoords x).Nonempty := Finset.card_pos.mp (by omega)
  rw [innerLasVegas, RandomizedDecisionTree.expectedCost_uniformMixture,
    Fintype.expect_eq_sum_div_card]
  have hNpos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin m)) := by positivity
  have hsum_steps :
      (∑ π : Equiv.Perm (Fin m), (pairSteps (List.ofFn π) x : ℝ)) =
        (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
          (((m : ℝ) + 1) / (((activeCoords x).card : ℝ) + 1)) := by
    have hcard_pos : (0 : ℝ) < ((activeCoords x).card : ℝ) + 1 := by positivity
    simp_rw [pairSteps_ofFn_eq _ x hne, Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hdouble :
        ∑ π : Equiv.Perm (Fin m),
          ((Finset.univ.filter fun j : Fin m =>
            j ∉ activeCoords x ∧ ∀ s ∈ activeCoords x, π.symm j < π.symm s).card : ℝ) =
        ∑ j ∈ (activeCoords x)ᶜ,
          ((Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
            ∀ s ∈ activeCoords x, π.symm j < π.symm s).card : ℝ) := by
      have h1 : ∀ π : Equiv.Perm (Fin m),
          ((Finset.univ.filter fun j : Fin m =>
            j ∉ activeCoords x ∧ ∀ s ∈ activeCoords x, π.symm j < π.symm s).card : ℝ) =
          ∑ j ∈ (activeCoords x)ᶜ,
            if ∀ s ∈ activeCoords x, π.symm j < π.symm s then (1 : ℝ) else 0 := fun π => by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
          mul_one]
        congr 2
        ext j
        simp [Finset.mem_filter, Finset.mem_compl]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
    rw [hdouble]
    have hterm : ∀ j ∈ (activeCoords x)ᶜ,
        ((Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
          ∀ s ∈ activeCoords x, π.symm j < π.symm s).card : ℝ) =
        (Fintype.card (Equiv.Perm (Fin m)) : ℝ) / (((activeCoords x).card : ℝ) + 1) := by
      intro j hj
      have hmul := card_perm_before_mul (activeCoords x) j (Finset.mem_compl.mp hj)
      have hmulR : (((activeCoords x).card : ℝ) + 1) *
          ((Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
            ∀ s ∈ activeCoords x, π.symm j < π.symm s).card : ℝ) =
          (Fintype.card (Equiv.Perm (Fin m)) : ℝ) := by exact_mod_cast hmul
      rw [eq_div_iff hcard_pos.ne', mul_comm]
      exact hmulR
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_compl, Fintype.card_fin,
      nsmul_eq_mul]
    have hcard_le : (activeCoords x).card ≤ m := by
      simpa using Finset.card_le_univ (activeCoords x)
    have hsub : ((m - (activeCoords x).card : ℕ) : ℝ) =
        (m : ℝ) - ((activeCoords x).card : ℝ) :=
      Nat.cast_sub hcard_le
    rw [hsub]
    field_simp
    ring
  have hle_sum :
      (∑ π : Equiv.Perm (Fin m), ((innerPairTree (List.ofFn π)).cost x : ℝ)) ≤
        2 * ∑ π : Equiv.Perm (Fin m), (pairSteps (List.ofFn π) x : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun π _ => by
      exact_mod_cast cost_innerPairTree_le_two_mul_pairSteps (List.ofFn π) x
  rw [div_le_iff₀ hNpos]
  calc
    _ ≤ 2 * ∑ π : Equiv.Perm (Fin m), (pairSteps (List.ofFn π) x : ℝ) := hle_sum
    _ = 2 * (((m : ℝ) + 1) / (((activeCoords x).card : ℝ) + 1)) *
          (Fintype.card (Equiv.Perm (Fin m)) : ℝ) := by rw [hsum_steps]; ring

/-- **Constant expected query complexity of `h`** (`main.tex:358-359`, `R₀(h) = O(1)`): on every
valid input of `h`, the expected query count of `innerLasVegas m` is strictly less than `4` for
even `m ≥ 2` (and at most `4` for all `m ≥ 2`). -/
theorem innerLasVegas_expectedCost_lt_four {m : ℕ} (hm : 2 ≤ m) (heven : Even m)
    {x : Fin 2 × Fin m → Bool} (hx : IsInnerOne m x ∨ IsInnerZero m x) :
    (innerLasVegas m).expectedCost x < 4 := by
  have hS : m / 2 ≤ (activeCoords x).card := half_le_card_activeCoords hx
  have hdiv := innerLasVegas_expectedCost_le_ratio hm hx
  have hden_pos : (0 : ℝ) < ((activeCoords x).card : ℝ) + 1 := by positivity
  have hbound : 2 * (((m : ℝ) + 1) / (((activeCoords x).card : ℝ) + 1)) < 4 := by
    rw [mul_div_assoc', div_lt_iff₀ hden_pos]
    have h2S : (m : ℝ) ≤ 2 * ((activeCoords x).card : ℝ) := by
      have hnat : m ≤ 2 * (activeCoords x).card := by
        obtain ⟨k, rfl⟩ := heven; omega
      exact_mod_cast hnat
    linarith
  exact lt_of_le_of_lt hdiv hbound

/-- **Exact worst-case probability for `innerLasVegas`** (`main.tex:357`): when `m` is even and the
nonzero half has weight `m / 2`, the probability of taking the maximum `m / 2 + 1` pair steps is
exact `(Nat.choose m (m / 2))⁻¹`. -/
theorem innerLasVegas_worstPairSteps_prob {m : ℕ} (hm : 2 ≤ m) (heven : Even m)
    {x : Fin 2 × Fin m → Bool} (hcard : (activeCoords x).card = m / 2) :
    ((Finset.univ.filter fun π : Equiv.Perm (Fin m) =>
      pairSteps (List.ofFn π) x = m / 2 + 1).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) = (Nat.choose m (m / 2) : ℝ)⁻¹ := by
  have hne : (activeCoords x).Nonempty := Finset.card_pos.mp (by omega)
  have hle_m : m / 2 ≤ m := Nat.div_le_self m 2
  let initSet : Finset (Fin m) := Finset.univ.filter fun k : Fin m => k.val < m / 2
  have hinit_card : initSet.card = m / 2 := by
    have hbij : initSet = Finset.univ.image (fun r : Fin (m / 2) =>
        (⟨r.val, lt_of_lt_of_le r.isLt hle_m⟩ : Fin m)) := by
      ext k
      simp only [initSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h => ⟨⟨k.val, h⟩, rfl⟩, fun ⟨r, hr⟩ => hr ▸ r.isLt⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h =>
      Fin.ext (by simpa using congrArg Fin.val h)), Finset.card_univ, Fintype.card_fin]
  let fiber : Finset (Fin m) → Finset (Equiv.Perm (Fin m)) := fun A =>
    Finset.univ.filter fun π : Equiv.Perm (Fin m) => initSet.image π = A
  let family : Finset (Finset (Fin m)) := Finset.powersetCard (m / 2) (Finset.univ : Finset (Fin m))
  have hA0 : (activeCoords x)ᶜ ∈ family := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_compl, Fintype.card_fin, hcard]
    obtain ⟨k, rfl⟩ := heven; omega
  have heq_filter :
      (Finset.univ.filter fun π : Equiv.Perm (Fin m) => pairSteps (List.ofFn π) x = m / 2 + 1) =
        fiber (activeCoords x)ᶜ := by
    ext π
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, pairSteps_ofFn_eq π x hne]
    constructor
    · intro h
      have hsub : (Finset.univ.filter fun j : Fin m =>
          j ∉ activeCoords x ∧ ∀ s ∈ activeCoords x, π.symm j < π.symm s) ⊆
          (activeCoords x)ᶜ := fun j hj => Finset.mem_compl.mpr (Finset.mem_filter.mp hj).2.1
      have hcompl_card : (activeCoords x)ᶜ.card = m / 2 := by
        rw [Finset.card_compl, Fintype.card_fin, hcard]
        obtain ⟨k, rfl⟩ := heven; omega
      have hall : (Finset.univ.filter fun j : Fin m =>
          j ∉ activeCoords x ∧ ∀ s ∈ activeCoords x, π.symm j < π.symm s) = (activeCoords x)ᶜ :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hcomp_lt : ∀ j ∈ (activeCoords x)ᶜ, (π.symm j).val < m / 2 := by
        intro j hj
        have hj' := (Finset.mem_filter.mp (hall ▸ hj)).2.2
        have hlt_all : ∀ s ∈ activeCoords x, (π.symm j).val < (π.symm s).val := fun s hs =>
          Fin.lt_def.mp (hj' s hs)
        by_contra hge
        push Not at hge
        have hsub2 : (activeCoords x).image π.symm ⊆
            Finset.univ.filter fun k : Fin m => m / 2 < k.val := by
          intro k hk
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact lt_of_le_of_lt hge (hlt_all s hs)
        have hcard1 : ((activeCoords x).image π.symm).card = m / 2 := by
          rw [Finset.card_image_of_injective _ π.symm.injective, hcard]
        have hcard2 :
            (Finset.univ.filter fun k : Fin m => m / 2 < k.val).card ≤ m - (m / 2 + 1) := by
          have hdisj : Disjoint (Finset.univ.filter fun k : Fin m => m / 2 < k.val)
              (Finset.univ.filter fun k : Fin m => k.val ≤ m / 2) := by
            rw [Finset.disjoint_left]
            intro k h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            omega
          have hunion : (Finset.univ.filter fun k : Fin m => m / 2 < k.val).card +
              (Finset.univ.filter fun k : Fin m => k.val ≤ m / 2).card ≤ m := by
            rw [← Finset.card_union_of_disjoint hdisj]
            exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
          have hle_cnt : m / 2 + 1 ≤ (Finset.univ.filter fun k : Fin m => k.val ≤ m / 2).card := by
            have hsub3 : (Finset.univ.image fun r : Fin (m / 2 + 1) =>
                (⟨r.val, by obtain ⟨k, rfl⟩ := heven; omega⟩ : Fin m)) ⊆
                Finset.univ.filter fun k : Fin m => k.val ≤ m / 2 := by
              intro k hk
              obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              omega
            have := Finset.card_le_card hsub3
            rw [Finset.card_image_of_injective _ (fun a b hab =>
              Fin.ext (by simpa using congrArg Fin.val hab)), Finset.card_univ,
              Fintype.card_fin] at this
            exact this
          omega
        have := Finset.card_le_card hsub2
        obtain ⟨k, rfl⟩ := heven
        omega
      refine Finset.eq_of_subset_of_card_le (fun j hj => ?_) ?_
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        by_contra hnot
        have hs : π k ∈ activeCoords x := by simpa using hnot
        have himg_sub : (activeCoords x)ᶜ.image π.symm ⊆ initSet.erase k := by
          intro r hr
          obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hr
          refine Finset.mem_erase.mpr
            ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomp_lt j' hj'⟩⟩
          intro heq
          have : j' = π k := by simpa using congrArg π heq
          exact (Finset.mem_compl.mp hj') (this ▸ hs)
        have h1 := Finset.card_le_card himg_sub
        rw [Finset.card_image_of_injective _ π.symm.injective, hcompl_card,
          Finset.card_erase_of_mem hk, hinit_card] at h1
        omega
      · rw [Finset.card_image_of_injective _ π.injective, hinit_card, hcompl_card]
    · intro himg
      have hset : (Finset.univ.filter fun j : Fin m =>
          j ∉ activeCoords x ∧ ∀ s ∈ activeCoords x, π.symm j < π.symm s) =
          (activeCoords x)ᶜ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
        constructor
        · exact fun h => h.1
        · intro hj
          refine ⟨hj, fun s hs => ?_⟩
          have hj_in : j ∈ initSet.image π := himg ▸ Finset.mem_compl.mpr hj
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj_in
          have hk_lt : k.val < m / 2 := (Finset.mem_filter.mp hk).2
          have hs_not : π.symm s ∉ initSet := fun h => by
            have : s ∈ (activeCoords x)ᶜ :=
              himg ▸ Finset.mem_image.mpr ⟨π.symm s, h, π.apply_symm_apply s⟩
            exact (Finset.mem_compl.mp this) hs
          have hs_ge : m / 2 ≤ (π.symm s).val := by
            simp only [initSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hs_not
            exact hs_not
          rw [Equiv.symm_apply_apply]
          exact Fin.lt_def.mpr (lt_of_lt_of_le hk_lt hs_ge)
      rw [hset, Finset.card_compl, Fintype.card_fin, hcard]
      obtain ⟨k, rfl⟩ := heven; omega
  have hsame : ∀ A ∈ family, (fiber A).card = (fiber (activeCoords x)ᶜ).card := fun A hA => by
    have hAcard : A.card = (activeCoords x)ᶜ.card := by
      rw [(Finset.mem_powersetCard.mp hA).2, (Finset.mem_powersetCard.mp hA0).2]
    have hAc_card : Aᶜ.card = (activeCoords x).card := by
      rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hA).2, hcard]
      obtain ⟨k, rfl⟩ := heven; omega
    obtain ⟨e₁⟩ := Fintype.card_eq.mp
      (show Fintype.card {z : Fin m // z ∈ A} = Fintype.card {z : Fin m // z ∈ (activeCoords x)ᶜ} by
        rw [Fintype.card_coe, Fintype.card_coe, hAcard])
    obtain ⟨e₂⟩ := Fintype.card_eq.mp
      (show Fintype.card {z : Fin m // z ∉ A} = Fintype.card {z : Fin m // z ∉ (activeCoords x)ᶜ} by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
          Fintype.card_coe, hAcard])
    classical
    let τ : Equiv.Perm (Fin m) :=
      (Equiv.sumCompl (· ∈ A)).symm.trans
        ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ (activeCoords x)ᶜ)))
    have hτ_mem : ∀ z : Fin m, τ z ∈ (activeCoords x)ᶜ ↔ z ∈ A := fun z => by
      by_cases hz : z ∈ A
      · simp only [τ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hz,
          Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl, hz, iff_true]
        exact (e₁ ⟨z, hz⟩).2
      · simp only [τ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hz,
          Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr, hz, iff_false]
        exact (e₂ ⟨z, hz⟩).2
    refine Finset.card_bij (fun π _ => π.trans τ) ?_ ?_ ?_
    · intro π hπ
      have hπ' := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext z
      simp only [Finset.mem_image, Equiv.trans_apply]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact (hτ_mem (π k)).mpr (hπ' ▸ Finset.mem_image_of_mem π hk)
      · intro hz
        have h1 : τ.symm z ∈ A := (hτ_mem (τ.symm z)).mp (by simpa using hz)
        obtain ⟨k, hk, hk'⟩ := Finset.mem_image.mp (hπ' ▸ h1)
        exact ⟨k, hk, by simp [hk']⟩
    · intro π₁ _ π₂ _ h
      have h' := congrArg (fun σ => σ.trans τ.symm) h
      simpa [Equiv.trans_assoc] using h'
    · intro σ hσ
      have hσ' := (Finset.mem_filter.mp hσ).2
      refine ⟨σ.trans τ.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · ext z
        simp only [Finset.mem_image, Equiv.trans_apply]
        constructor
        · rintro ⟨k, hk, rfl⟩
          have hmem : σ k ∈ (activeCoords x)ᶜ := hσ' ▸ Finset.mem_image_of_mem σ hk
          exact (hτ_mem (τ.symm (σ k))).mp (by simpa using hmem)
        · intro hz
          obtain ⟨k, hk, hk'⟩ := Finset.mem_image.mp (hσ' ▸ (hτ_mem z).mpr hz)
          exact ⟨k, hk, by simp [hk']⟩
      · exact Equiv.ext fun a => Equiv.apply_symm_apply τ (σ a)
  have hpart : (Finset.univ : Finset (Equiv.Perm (Fin m))) = family.biUnion fiber := by
    ext π
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff]
    refine ⟨initSet.image π, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ π.injective, hinit_card]⟩
  have hdisj : Set.PairwiseDisjoint (family : Set (Finset (Fin m))) fiber := by
    intro A₁ _ A₂ _ hne
    change Disjoint (fiber A₁) (fiber A₂)
    rw [Finset.disjoint_left]
    intro π h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hcard_univ : Fintype.card (Equiv.Perm (Fin m)) =
      Nat.choose m (m / 2) * (fiber (activeCoords x)ᶜ).card := by
    rw [← Finset.card_univ, hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl hsame,
      Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [heq_filter, hcard_univ]
  have hchoose_pos : (0 : ℝ) < (Nat.choose m (m / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hle_m)
  have hfib_pos : (0 : ℝ) < ((fiber (activeCoords x)ᶜ).card : ℝ) := by
    have hpos : 0 < Fintype.card (Equiv.Perm (Fin m)) := Fintype.card_pos
    rw [hcard_univ] at hpos
    exact Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left hpos)
  rw [Nat.cast_mul, div_eq_iff (mul_ne_zero hchoose_pos.ne' hfib_pos.ne'),
    inv_mul_cancel_left₀ hchoose_pos.ne']

end Papers.arxiv_2502_09240
