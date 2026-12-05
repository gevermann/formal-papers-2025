/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Yan, "On the spectral identities and
   fundamental properties of one-sided Drazin inverses in Banach algebras", arXiv:2504.18995v1,
   https://arxiv.org/abs/2504.18995v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GeneralizedInverse.OneSidedDrazin
public import PaperLib.Analysis.Spectral.GeneralizedDrazin.OneSided

/-!
# Shared Intertwining Formulas for One-Sided Regularity and (Generalized) Drazin Inverses

Abstract ring-theoretic and Banach-algebraic intertwining lemmas shared between Sections 3 and 4
of Kai Yan's paper (`arXiv:2504.18995`), covering one-sided regularity, one-sided strongly
$\pi$-regularity, one-sided Drazin inverses with explicit formulas, and one-sided generalized
Drazin inverses with Neumann-series defect corrections, together with right-hand duals via
`MulOpposite`.

All declarations live inside `namespace Papers.«arxiv-2504.18995»`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2504_18995

open GeneralizedInverse GeneralizedDrazin

section RingIntertwining

variable {R : Type*} [Ring R]

private lemma commute_mul_self_of_intertwine {u v P Q : R}
    (hPu : P * u = v * P) (hQu : u * Q = Q * v) : Commute v (P * Q) := by
  change v * (P * Q) = (P * Q) * v
  calc v * (P * Q) = (v * P) * Q := by rw [mul_assoc]
    _ = (P * u) * Q := by rw [hPu]
    _ = P * (u * Q) := by rw [mul_assoc]
    _ = P * (Q * v) := by rw [hQu]
    _ = (P * Q) * v := by rw [mul_assoc]

private lemma pow_intertwine_left {u v P : R} (hPu : P * u = v * P) (k : ℕ) :
    P * u ^ k = v ^ k * P := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc P * u ^ (k + 1) = P * (u ^ k * u) := by rw [pow_succ]
      _ = (P * u ^ k) * u := by rw [mul_assoc]
      _ = v ^ k * (P * u) := by rw [ih, mul_assoc]
      _ = v ^ k * (v * P) := by rw [hPu]
      _ = v ^ (k + 1) * P := by rw [← mul_assoc, ← pow_succ]

private lemma commute_mul_self_left {u x : R} (h1 : u * x * u = x * u ^ 2) :
    Commute u (x * u) := by
  change u * (x * u) = (x * u) * u
  rw [← mul_assoc, h1, sq, mul_assoc]

private lemma commute_mul_self_right {u x : R} (h1 : u * x * u = u ^ 2 * x) :
    Commute u (u * x) := by
  change u * (u * x) = (u * x) * u
  rw [← mul_assoc, h1, sq, mul_assoc]

private lemma pow_succ_mul_pow_eq_mul_pow_of_commute {y v : R}
    (hcomm : Commute v (y * v)) : ∀ k : ℕ, y ^ (k + 1) * v ^ k = y * (y * v) ^ k
  | 0 => by simp
  | k + 1 => by
    have hpow : (y * v) * v ^ k = v ^ k * (y * v) := hcomm.symm.pow_right k
    calc y ^ (k + 2) * v ^ (k + 1)
        = (y ^ (k + 1) * y) * (v * v ^ k) := by rw [pow_succ y (k + 1), pow_succ' v k]
      _ = y ^ (k + 1) * ((y * v) * v ^ k) := by simp only [mul_assoc]
      _ = y ^ (k + 1) * (v ^ k * (y * v)) := by rw [hpow]
      _ = (y ^ (k + 1) * v ^ k) * (y * v) := by rw [mul_assoc]
      _ = (y * (y * v) ^ k) * (y * v) := by rw [pow_succ_mul_pow_eq_mul_pow_of_commute hcomm k]
      _ = y * (y * v) ^ (k + 1) := by rw [mul_assoc, ← pow_succ]

private lemma one_sub_pow_eq_of_idempotent {P p Q : R}
    (hp2 : p * p = p) (hcomm : Commute (Q * P) p) :
    ∀ k : ℕ, (1 - P * p * Q) ^ k =
      1 - P * p * (∑ j ∈ Finset.range k, (1 - Q * P) ^ j) * Q
  | 0 => by simp
  | k + 1 => by
    let r : ℕ → R := fun m ↦ ∑ j ∈ Finset.range m, (1 - Q * P) ^ j
    have hr_succ : r (k + 1) = 1 + r k * (1 - Q * P) := by
      dsimp only [r]
      rw [Finset.sum_range_succ', pow_zero, add_comm]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← pow_succ]
    have ih := one_sub_pow_eq_of_idempotent hp2 hcomm k
    have hp_rk : Commute (r k) p := by
      refine Finset.sum_induction _ (fun y ↦ Commute y p)
        (fun _ _ ha hb ↦ ha.add_left hb) (Commute.zero_left p) fun j _ ↦ ?_
      exact ((Commute.one_left p).sub_left hcomm).pow_left j
    have hquad : P * p * r k * Q * (P * p * Q) = P * p * (r k * (Q * P)) * Q := by
      calc P * p * r k * Q * (P * p * Q)
          = P * p * r k * ((Q * P) * p) * Q := by simp only [mul_assoc]
        _ = P * p * (r k * p) * (Q * P) * Q := by rw [hcomm.eq]; simp only [mul_assoc]
        _ = P * (p * p) * r k * (Q * P) * Q := by rw [hp_rk.eq]; simp only [mul_assoc]
        _ = P * p * (r k * (Q * P)) * Q := by rw [hp2]; simp only [mul_assoc]
    calc (1 - P * p * Q) ^ (k + 1)
        = (1 - P * p * Q) ^ k * (1 - P * p * Q) := pow_succ _ k
      _ = (1 - P * p * r k * Q) * (1 - P * p * Q) := by rw [ih]
      _ = 1 - P * p * Q - P * p * r k * Q + P * p * r k * Q * (P * p * Q) := by noncomm_ring
      _ = 1 - P * p * Q - P * p * r k * Q + P * p * (r k * (Q * P)) * Q := by rw [hquad]
      _ = 1 - P * p * (1 + r k * (1 - Q * P)) * Q := by noncomm_ring
      _ = 1 - P * p * r (k + 1) * Q := by rw [← hr_succ]

/-- Abstract intertwining transfer of left regularity: if `x * u^2 = u`, then
`S_v + P * x * Q` is a left regular inverse of `v`. -/
theorem intertwining_leftRegular_witness {u v P Q S_v x : R}
    (hPu : P * u = v * P) (hQu : u * Q = Q * v) (hSv_l : S_v * v = 1 - P * Q)
    (hx : x * u ^ 2 = u) :
    (S_v + P * x * Q) * v ^ 2 = v := by
  have hcomm : Commute v (P * Q) := commute_mul_self_of_intertwine hPu hQu
  calc (S_v + P * x * Q) * v ^ 2
      = S_v * v * v + P * x * (Q * v) * v := by rw [add_mul, sq]; simp only [mul_assoc]
    _ = (1 - P * Q) * v + P * x * (u * Q) * v := by rw [hSv_l, ← hQu]
    _ = (1 - P * Q) * v + P * (x * (u * (Q * v))) := by simp only [mul_assoc]
    _ = (1 - P * Q) * v + P * (x * u ^ 2) * Q := by rw [← hQu, sq]; simp only [mul_assoc]
    _ = v - (P * Q) * v + (P * u) * Q := by rw [hx, sub_mul, one_mul, mul_assoc P u Q]
    _ = v - v * (P * Q) + v * (P * Q) := by rw [← hcomm.eq, hPu]; simp only [mul_assoc]
    _ = v := sub_add_cancel _ _

/-- Abstract intertwining transfer of right regularity: if `u^2 * x = u`, then
`S_v + P * x * Q` is a right regular inverse of `v`. -/
theorem intertwining_rightRegular_witness {u v P Q S_v x : R}
    (hPu : P * u = v * P) (hQu : u * Q = Q * v) (hSv_r : v * S_v = 1 - P * Q)
    (hx : u ^ 2 * x = u) :
    v ^ 2 * (S_v + P * x * Q) = v := by
  have h := intertwining_leftRegular_witness (R := Rᵐᵒᵖ)
    (u := MulOpposite.op u) (v := MulOpposite.op v)
    (P := MulOpposite.op Q) (Q := MulOpposite.op P) (S_v := MulOpposite.op S_v)
    (x := MulOpposite.op x)
    (by rw [← MulOpposite.op_mul, hQu, MulOpposite.op_mul])
    (by rw [← MulOpposite.op_mul, hPu, MulOpposite.op_mul])
    (by rw [← MulOpposite.op_mul, hSv_r, MulOpposite.op_sub, MulOpposite.op_one,
      MulOpposite.op_mul])
    (by rw [← MulOpposite.op_pow, ← MulOpposite.op_mul, hx])
  apply MulOpposite.op_injective
  simpa only [MulOpposite.op_pow, MulOpposite.op_mul, MulOpposite.op_add, mul_assoc] using h

/-- Abstract intertwining transfer of left strongly π-regularity with exponent `k`. -/
theorem intertwining_leftStronglyPiRegular_witness {u v P Q S_v x : R} {k : ℕ}
    (hPu : P * u = v * P) (hQu : u * Q = Q * v)
    (hSv_l : S_v * v = 1 - P * Q) (hSv_r : v * S_v = 1 - P * Q)
    (hx1 : u * x * u = x * u ^ 2) (hx2 : x * u ^ (k + 1) = u ^ k) :
    v * (S_v + P * x * Q) * v = (S_v + P * x * Q) * v ^ 2 ∧
      (S_v + P * x * Q) * v ^ (k + 1) = v ^ k := by
  have hcomm : Commute v (P * Q) := commute_mul_self_of_intertwine hPu hQu
  have h1 : v * (S_v + P * x * Q) * v = (S_v + P * x * Q) * v ^ 2 := by
    have hl : v * (S_v + P * x * Q) * v = (1 - P * Q) * v + P * (u * x * u) * Q := by
      calc v * (S_v + P * x * Q) * v
          = (v * S_v) * v + (v * P) * x * (Q * v) := by noncomm_ring
        _ = (1 - P * Q) * v + P * (u * x * u) * Q := by
          rw [hSv_r, ← hPu, ← hQu]; simp only [mul_assoc]
    have hr : (S_v + P * x * Q) * v ^ 2 = (1 - P * Q) * v + P * (x * u ^ 2) * Q := by
      calc (S_v + P * x * Q) * v ^ 2
          = (S_v * v) * v + P * x * (Q * v) * v := by
            rw [add_mul, sq]; simp only [mul_assoc]
        _ = (1 - P * Q) * v + P * x * (u * Q) * v := by rw [hSv_l, ← hQu]
        _ = (1 - P * Q) * v + P * (x * (u * (Q * v))) := by simp only [mul_assoc]
        _ = (1 - P * Q) * v + P * (x * u ^ 2) * Q := by
          rw [← hQu, sq]; simp only [mul_assoc]
    rw [hl, hr, hx1]
  have h2 : (S_v + P * x * Q) * v ^ (k + 1) = v ^ k := by
    have hQk : Q * v ^ (k + 1) = u ^ (k + 1) * Q :=
      (pow_intertwine_left hQu.symm (k + 1))
    have hPk : P * u ^ k = v ^ k * P := pow_intertwine_left hPu k
    have hcomm_k : Commute (v ^ k) (P * Q) := hcomm.pow_left k
    calc (S_v + P * x * Q) * v ^ (k + 1)
        = S_v * (v * v ^ k) + P * x * (Q * v ^ (k + 1)) := by
          rw [add_mul, pow_succ']; simp only [mul_assoc]
      _ = (1 - P * Q) * v ^ k + P * (x * u ^ (k + 1)) * Q := by
        rw [← mul_assoc S_v v (v ^ k), hSv_l, hQk]; simp only [mul_assoc]
      _ = v ^ k - (P * Q) * v ^ k + (P * u ^ k) * Q := by
        rw [hx2, sub_mul, one_mul, mul_assoc P (u ^ k) Q]
      _ = v ^ k - v ^ k * (P * Q) + v ^ k * (P * Q) := by
        rw [← hcomm_k.eq, hPk]; simp only [mul_assoc]
      _ = v ^ k := sub_add_cancel _ _
  exact ⟨h1, h2⟩

/-- Abstract intertwining transfer of right strongly π-regularity with exponent `k`. -/
theorem intertwining_rightStronglyPiRegular_witness {u v P Q S_v x : R} {k : ℕ}
    (hPu : P * u = v * P) (hQu : u * Q = Q * v)
    (hSv_l : S_v * v = 1 - P * Q) (hSv_r : v * S_v = 1 - P * Q)
    (hx1 : u * x * u = u ^ 2 * x) (hx2 : u ^ (k + 1) * x = u ^ k) :
    v * (S_v + P * x * Q) * v = v ^ 2 * (S_v + P * x * Q) ∧
      v ^ (k + 1) * (S_v + P * x * Q) = v ^ k := by
  have h := intertwining_leftStronglyPiRegular_witness (R := Rᵐᵒᵖ)
    (u := MulOpposite.op u) (v := MulOpposite.op v)
    (P := MulOpposite.op Q) (Q := MulOpposite.op P) (S_v := MulOpposite.op S_v)
    (x := MulOpposite.op x) (k := k)
    (by rw [← MulOpposite.op_mul, hQu, MulOpposite.op_mul])
    (by rw [← MulOpposite.op_mul, hPu, MulOpposite.op_mul])
    (by rw [← MulOpposite.op_mul, hSv_r, MulOpposite.op_sub, MulOpposite.op_one,
      MulOpposite.op_mul])
    (by rw [← MulOpposite.op_mul, hSv_l, MulOpposite.op_sub, MulOpposite.op_one,
      MulOpposite.op_mul])
    (by rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← mul_assoc, hx1,
      ← MulOpposite.op_pow, ← MulOpposite.op_mul])
    (by rw [← MulOpposite.op_pow, ← MulOpposite.op_mul, hx2, MulOpposite.op_pow])
  constructor
  · apply MulOpposite.op_injective
    simpa only [MulOpposite.op_mul, MulOpposite.op_add, MulOpposite.op_pow, mul_assoc] using h.1
  · apply MulOpposite.op_injective
    simpa only [MulOpposite.op_mul, MulOpposite.op_add, MulOpposite.op_pow, mul_assoc] using h.2

/-- Abstract intertwining transfer of a left Drazin inverse of index `k`, giving the explicit
formula `(1 - P * p * r * Q) * S_v + P * x * Q` where `p = 1 - x * u` and
`r = ∑ j ∈ Finset.range k, (1 - Q * P) ^ j`. -/
theorem intertwining_leftDrazin_witness {u v P Q S_u S_v x : R} {k : ℕ}
    (hPu : P * u = v * P) (hQu : u * Q = Q * v)
    (hPSu : P * S_u = S_v * P) (hSuQ : S_u * Q = Q * S_v)
    (hSu_l : S_u * u = 1 - Q * P)
    (hSv_l : S_v * v = 1 - P * Q) (hSv_r : v * S_v = 1 - P * Q)
    (hSu_comm : ∀ z : R, Commute u z → Commute S_u z)
    (hx : IsLeftDrazinInverseOf u x k) :
    let p := 1 - x * u
    let r := ∑ j ∈ Finset.range k, (1 - Q * P) ^ j
    IsLeftDrazinInverseOf v ((1 - P * p * r * Q) * S_v + P * x * Q) k := by
  intro p r
  rw [isLeftDrazinInverseOf_iff] at hx
  rcases hx with ⟨hx1, hx2, hx3⟩
  let y₀ : R := S_v + P * x * Q
  have hpi := intertwining_leftStronglyPiRegular_witness hPu hQu hSv_l hSv_r hx1 hx3
  have hy_base : IsLeftDrazinInverseOf v (y₀ ^ (k + 1) * v ^ k) k :=
    isLeftDrazinInverseOf_pow_succ_mul hpi.1 hpi.2
  have hcomm_u_xu : Commute u (x * u) := commute_mul_self_left hx1
  have hcomm_u_p : Commute u p := (Commute.one_right u).sub_right hcomm_u_xu
  have hcomm_Su_p : Commute S_u p := hSu_comm p hcomm_u_p
  have hcomm_u_Su : Commute u S_u := (hSu_comm u (Commute.refl u)).symm
  have hQP_eq : Q * P = 1 - S_u * u := eq_sub_of_add_eq' (by rw [hSu_l, sub_add_cancel])
  have hcomm_QP_p : Commute (Q * P) p := by
    rw [hQP_eq]
    exact (Commute.one_left p).sub_left (hcomm_Su_p.mul_left hcomm_u_p)
  have hcomm_Su_QP : Commute S_u (Q * P) := by
    rw [hQP_eq]
    exact (Commute.one_right S_u).sub_right ((Commute.refl S_u).mul_right hcomm_u_Su.symm)
  have hp2 : p * p = p := isIdempotentElem_one_sub_mul_of_mul_self_left hx1 hx2
  have hxp : x * p = 0 := mul_one_sub_mul_eq_zero_of_mul_self_left hx2
  have hy₀v : y₀ * v = 1 - P * p * Q := by
    calc y₀ * v = S_v * v + P * x * (Q * v) := by simp only [y₀, add_mul, mul_assoc]
      _ = (1 - P * Q) + P * (x * u) * Q := by rw [hSv_l, ← hQu]; simp only [mul_assoc]
      _ = 1 - P * (1 - x * u) * Q := by noncomm_ring
      _ = 1 - P * p * Q := rfl
  have hcomm_v_y₀v : Commute v (y₀ * v) := by
    change v * (y₀ * v) = (y₀ * v) * v
    dsimp only [y₀]
    rw [← mul_assoc, hpi.1, sq, mul_assoc]
    simp only [mul_assoc]
  have hPxQ_absorb : ∀ m : ℕ, (P * x * Q) * (1 - P * p * Q) ^ m = P * x * Q := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep : (P * x * Q) * (1 - P * p * Q) = P * x * Q := by
        calc (P * x * Q) * (1 - P * p * Q)
            = P * x * Q - P * x * ((Q * P) * p) * Q := by noncomm_ring
          _ = P * x * Q - P * (x * p) * (Q * P) * Q := by
            rw [hcomm_QP_p.eq]; simp only [mul_assoc]
          _ = P * x * Q := by rw [hxp]; noncomm_ring
      rw [pow_succ', ← mul_assoc, hstep, ih]
  have hpow_1sub : (1 - P * p * Q) ^ k = 1 - P * p * r * Q :=
    one_sub_pow_eq_of_idempotent hp2 hcomm_QP_p k
  have hcomm_Su_r : Commute S_u r := by
    refine Finset.sum_induction _ (fun y ↦ Commute S_u y)
      (fun _ _ ha hb ↦ ha.add_right hb) (Commute.zero_right S_u) fun j _ ↦ ?_
    exact ((Commute.one_right S_u).sub_right hcomm_Su_QP).pow_right j
  have hcomm_Sv : S_v * (1 - P * p * r * Q) = (1 - P * p * r * Q) * S_v := by
    have hmove : S_v * (P * p * r * Q) = (P * p * r * Q) * S_v := by
      calc S_v * (P * p * r * Q)
          = (S_v * P) * p * r * Q := by simp only [mul_assoc]
        _ = P * (S_u * p) * r * Q := by rw [← hPSu]; simp only [mul_assoc]
        _ = P * p * (S_u * r) * Q := by rw [hcomm_Su_p.eq]; simp only [mul_assoc]
        _ = P * p * r * (S_u * Q) := by rw [hcomm_Su_r.eq]; simp only [mul_assoc]
        _ = (P * p * r * Q) * S_v := by rw [hSuQ]; simp only [mul_assoc]
    rw [mul_sub, sub_mul, mul_one, one_mul, hmove]
  have hy_eq : y₀ ^ (k + 1) * v ^ k = (1 - P * p * r * Q) * S_v + P * x * Q := by
    calc y₀ ^ (k + 1) * v ^ k
        = y₀ * (y₀ * v) ^ k := pow_succ_mul_pow_eq_mul_pow_of_commute hcomm_v_y₀v k
      _ = (S_v + P * x * Q) * (1 - P * p * Q) ^ k := by rw [hy₀v]
      _ = S_v * (1 - P * p * r * Q) + (P * x * Q) * (1 - P * p * Q) ^ k := by
        rw [add_mul, hpow_1sub]
      _ = (1 - P * p * r * Q) * S_v + P * x * Q := by rw [hcomm_Sv, hPxQ_absorb]
  rwa [← hy_eq]

/-- Reordered factor variant `(1 - P * r * p * Q) * S_v + P * x * Q` of
`intertwining_leftDrazin_witness`. -/
theorem intertwining_leftDrazin_witness' {u v P Q S_u S_v x : R} {k : ℕ}
    (hPu : P * u = v * P) (hQu : u * Q = Q * v)
    (hPSu : P * S_u = S_v * P) (hSuQ : S_u * Q = Q * S_v)
    (hSu_l : S_u * u = 1 - Q * P)
    (hSv_l : S_v * v = 1 - P * Q) (hSv_r : v * S_v = 1 - P * Q)
    (hSu_comm : ∀ z : R, Commute u z → Commute S_u z)
    (hx : IsLeftDrazinInverseOf u x k) :
    let p := 1 - x * u
    let r := ∑ j ∈ Finset.range k, (1 - Q * P) ^ j
    IsLeftDrazinInverseOf v ((1 - P * r * p * Q) * S_v + P * x * Q) k := by
  intro p r
  have hw := intertwining_leftDrazin_witness hPu hQu hPSu hSuQ hSu_l hSv_l hSv_r hSu_comm hx
  rcases (isLeftDrazinInverseOf_iff.mp hx) with ⟨hx1, _, _⟩
  have hcomm_u_p : Commute u p := (Commute.one_right u).sub_right (commute_mul_self_left hx1)
  have hcomm_Su_p : Commute S_u p := hSu_comm p hcomm_u_p
  have hQP_eq : Q * P = 1 - S_u * u := eq_sub_of_add_eq' (by rw [hSu_l, sub_add_cancel])
  have hcomm_QP_p : Commute (Q * P) p := by
    rw [hQP_eq]
    exact (Commute.one_left p).sub_left (hcomm_Su_p.mul_left hcomm_u_p)
  have hcomm_r_p : Commute r p := by
    refine Finset.sum_induction _ (fun y ↦ Commute y p)
      (fun _ _ ha hb ↦ ha.add_left hb) (Commute.zero_left p) fun j _ ↦ ?_
    exact ((Commute.one_left p).sub_left hcomm_QP_p).pow_left j
  have heq : (1 - P * p * r * Q) * S_v + P * x * Q = (1 - P * r * p * Q) * S_v + P * x * Q := by
    rw [mul_assoc P p r, ← hcomm_r_p.eq, ← mul_assoc P r p]
  rwa [← heq]

/-- Abstract intertwining transfer of a right Drazin inverse of index `k`, giving the explicit
formula `(1 - P * p * r * Q) * S_v + P * x * Q` where `p = 1 - u * x` and
`r = ∑ j ∈ Finset.range k, (1 - Q * P) ^ j`. -/
theorem intertwining_rightDrazin_witness {u v P Q S_u S_v x : R} {k : ℕ}
    (hPu : P * u = v * P) (hQu : u * Q = Q * v)
    (hPSu : P * S_u = S_v * P) (hSuQ : S_u * Q = Q * S_v)
    (hSu_r : u * S_u = 1 - Q * P)
    (hSv_l : S_v * v = 1 - P * Q) (hSv_r : v * S_v = 1 - P * Q)
    (hSu_comm : ∀ z : R, Commute u z → Commute S_u z)
    (hx : IsRightDrazinInverseOf u x k) :
    let p := 1 - u * x
    let r := ∑ j ∈ Finset.range k, (1 - Q * P) ^ j
    IsRightDrazinInverseOf v ((1 - P * p * r * Q) * S_v + P * x * Q) k := by
  intro p r
  have hop := intertwining_leftDrazin_witness (R := Rᵐᵒᵖ)
    (u := MulOpposite.op u) (v := MulOpposite.op v)
    (P := MulOpposite.op Q) (Q := MulOpposite.op P)
    (S_u := MulOpposite.op S_u) (S_v := MulOpposite.op S_v)
    (x := MulOpposite.op x) (k := k)
    (by rw [← MulOpposite.op_mul, hQu, MulOpposite.op_mul])
    (by rw [← MulOpposite.op_mul, hPu, MulOpposite.op_mul])
    (by rw [← MulOpposite.op_mul, hSuQ, MulOpposite.op_mul])
    (by rw [← MulOpposite.op_mul, hPSu, MulOpposite.op_mul])
    (by rw [← MulOpposite.op_mul, hSu_r, MulOpposite.op_sub, MulOpposite.op_one,
      MulOpposite.op_mul])
    (by rw [← MulOpposite.op_mul, hSv_r, MulOpposite.op_sub, MulOpposite.op_one,
      MulOpposite.op_mul])
    (by rw [← MulOpposite.op_mul, hSv_l, MulOpposite.op_sub, MulOpposite.op_one,
      MulOpposite.op_mul])
    (fun z hz ↦ by
      have hz' : Commute u z.unop := by
        change u * z.unop = z.unop * u
        apply MulOpposite.op_injective
        rw [MulOpposite.op_mul, MulOpposite.op_mul, MulOpposite.op_unop]
        exact hz.symm.eq
      have hs := hSu_comm z.unop hz'
      change MulOpposite.op S_u * z = z * MulOpposite.op S_u
      conv_lhs => rw [← MulOpposite.op_unop z, ← MulOpposite.op_mul]
      conv_rhs => rw [← MulOpposite.op_unop z, ← MulOpposite.op_mul]
      rw [hs.eq])
    (isLeftDrazinInverseOf_mulOpposite_iff.mpr hx)
  rcases (isRightDrazinInverseOf_iff.mp hx) with ⟨hx1, _, _⟩
  have hcomm_u_p : Commute u p := (Commute.one_right u).sub_right (commute_mul_self_right hx1)
  have hcomm_Su_p : Commute S_u p := hSu_comm p hcomm_u_p
  have hcomm_u_Su : Commute u S_u := (hSu_comm u (Commute.refl u)).symm
  have hQP_eq : Q * P = 1 - u * S_u := eq_sub_of_add_eq' (by rw [hSu_r, sub_add_cancel])
  have hcomm_QP_p : Commute (Q * P) p := by
    rw [hQP_eq]
    exact (Commute.one_left p).sub_left (hcomm_u_p.mul_left hcomm_Su_p)
  have hcomm_Su_QP : Commute S_u (Q * P) := by
    rw [hQP_eq]
    exact (Commute.one_right S_u).sub_right (hcomm_u_Su.symm.mul_right (Commute.refl S_u))
  have hcomm_Su_r : Commute S_u r := by
    refine Finset.sum_induction _ (fun y ↦ Commute S_u y)
      (fun _ _ ha hb ↦ ha.add_right hb) (Commute.zero_right S_u) fun j _ ↦ ?_
    exact ((Commute.one_right S_u).sub_right hcomm_Su_QP).pow_right j
  have hcomm_r_p : Commute r p := by
    refine Finset.sum_induction _ (fun y ↦ Commute y p)
      (fun _ _ ha hb ↦ ha.add_left hb) (Commute.zero_left p) fun j _ ↦ ?_
    exact ((Commute.one_left p).sub_left hcomm_QP_p).pow_left j
  have hcomm_Sv : S_v * (1 - P * p * r * Q) = (1 - P * p * r * Q) * S_v := by
    have hmove : S_v * (P * p * r * Q) = (P * p * r * Q) * S_v := by
      calc S_v * (P * p * r * Q)
          = (S_v * P) * p * r * Q := by simp only [mul_assoc]
        _ = P * (S_u * p) * r * Q := by rw [← hPSu]; simp only [mul_assoc]
        _ = P * p * (S_u * r) * Q := by rw [hcomm_Su_p.eq]; simp only [mul_assoc]
        _ = P * p * r * (S_u * Q) := by rw [hcomm_Su_r.eq]; simp only [mul_assoc]
        _ = (P * p * r * Q) * S_v := by rw [hSuQ]; simp only [mul_assoc]
    rw [mul_sub, sub_mul, mul_one, one_mul, hmove]
  have hop_eq : MulOpposite.op ((1 - P * p * r * Q) * S_v + P * x * Q) =
      (1 - MulOpposite.op Q * (1 - MulOpposite.op x * MulOpposite.op u) *
        (∑ j ∈ Finset.range k, (1 - MulOpposite.op P * MulOpposite.op Q) ^ j) *
          MulOpposite.op P) * MulOpposite.op S_v +
        MulOpposite.op Q * MulOpposite.op x * MulOpposite.op P := by
    have hr_op : (∑ j ∈ Finset.range k, (1 - MulOpposite.op P * MulOpposite.op Q) ^ j) =
        MulOpposite.op r := by
      dsimp only [r]
      suffices h : ∀ m : ℕ,
          (∑ j ∈ Finset.range m, (1 - MulOpposite.op P * MulOpposite.op Q) ^ j) =
            MulOpposite.op (∑ j ∈ Finset.range m, (1 - Q * P) ^ j) from h k
      intro m
      induction m with
      | zero => simp [MulOpposite.op_zero]
      | succ j ihj =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, MulOpposite.op_add, ihj]
        congr 1
    have hp_op : 1 - MulOpposite.op x * MulOpposite.op u = MulOpposite.op p := by
      simp only [p, MulOpposite.op_sub, MulOpposite.op_one, MulOpposite.op_mul]
    have hcomm_op : MulOpposite.op r * MulOpposite.op p = MulOpposite.op p * MulOpposite.op r := by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, hcomm_r_p.eq]
    rw [← hcomm_Sv, hr_op, hp_op]
    simp only [MulOpposite.op_add, MulOpposite.op_mul, MulOpposite.op_sub, MulOpposite.op_one,
      mul_assoc]
    rw [← mul_assoc (MulOpposite.op r) (MulOpposite.op p), hcomm_op, mul_assoc]
  dsimp only at hop
  rw [← hop_eq] at hop
  exact isLeftDrazinInverseOf_mulOpposite_iff.mp hop

/-- Reordered factor variant `(1 - P * r * p * Q) * S_v + P * x * Q` of
`intertwining_rightDrazin_witness`. -/
theorem intertwining_rightDrazin_witness' {u v P Q S_u S_v x : R} {k : ℕ}
    (hPu : P * u = v * P) (hQu : u * Q = Q * v)
    (hPSu : P * S_u = S_v * P) (hSuQ : S_u * Q = Q * S_v)
    (hSu_r : u * S_u = 1 - Q * P)
    (hSv_l : S_v * v = 1 - P * Q) (hSv_r : v * S_v = 1 - P * Q)
    (hSu_comm : ∀ z : R, Commute u z → Commute S_u z)
    (hx : IsRightDrazinInverseOf u x k) :
    let p := 1 - u * x
    let r := ∑ j ∈ Finset.range k, (1 - Q * P) ^ j
    IsRightDrazinInverseOf v ((1 - P * r * p * Q) * S_v + P * x * Q) k := by
  intro p r
  have hw := intertwining_rightDrazin_witness hPu hQu hPSu hSuQ hSu_r hSv_l hSv_r hSu_comm hx
  rcases (isRightDrazinInverseOf_iff.mp hx) with ⟨hx1, _, _⟩
  have hcomm_u_p : Commute u p := (Commute.one_right u).sub_right (commute_mul_self_right hx1)
  have hcomm_Su_p : Commute S_u p := hSu_comm p hcomm_u_p
  have hQP_eq : Q * P = 1 - u * S_u := eq_sub_of_add_eq' (by rw [hSu_r, sub_add_cancel])
  have hcomm_QP_p : Commute (Q * P) p := by
    rw [hQP_eq]
    exact (Commute.one_left p).sub_left (hcomm_u_p.mul_left hcomm_Su_p)
  have hcomm_r_p : Commute r p := by
    refine Finset.sum_induction _ (fun y ↦ Commute y p)
      (fun _ _ ha hb ↦ ha.add_left hb) (Commute.zero_left p) fun j _ ↦ ?_
    exact ((Commute.one_left p).sub_left hcomm_QP_p).pow_left j
  have heq : (1 - P * p * r * Q) * S_v + P * x * Q = (1 - P * r * p * Q) * S_v + P * x * Q := by
    rw [mul_assoc P p r, ← hcomm_r_p.eq, ← mul_assoc P r p]
  rwa [← heq]

end RingIntertwining

section BanachIntertwining

variable {A : Type*} [NormedRing A] [CompleteSpace A]

omit [CompleteSpace A] in
private lemma isQuasinilpotent_of_norm_pow_succ_le {a b : A}
    (hb : IsQuasinilpotent b) {C : ℝ} (hbound : ∀ k : ℕ, ‖a ^ (k + 1)‖ ≤ C * ‖b ^ k‖) :
    IsQuasinilpotent a := by
  let M : ℝ := max C 1
  have hM : 0 < M := by positivity
  let g : ℕ → ℝ := fun k ↦ ‖b ^ k‖ ^ (k : ℝ)⁻¹
  have hg_tendsto : Tendsto g atTop (𝓝 0) := hb.tendsto_norm_pow_rpow
  have hg_ev : ∀ᶠ n : ℕ in atTop, g (n - 1) ≤ 1 :=
    (hg_tendsto.comp (tendsto_sub_atTop_nat 1)).eventually_le_const (by norm_num)
  have h_bound_tendsto : Tendsto (fun n : ℕ ↦ M ^ (n : ℝ)⁻¹ * (g (n - 1)) ^ (1 / 2 : ℝ))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hcontM : Continuous fun t : ℝ ↦ M ^ t :=
      continuous_const.rpow continuous_id (fun _ ↦ Or.inl hM.ne')
    have h1 : Tendsto (fun n : ℕ ↦ M ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.rpow_zero] using (hcontM.tendsto 0).comp hinv
    have h2 : Tendsto (fun n : ℕ ↦ (g (n - 1)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have hcont : Continuous fun x : ℝ ↦ x ^ (1 / 2 : ℝ) :=
        Real.continuous_rpow_const (by norm_num)
      simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
        (hcont.tendsto 0).comp (hg_tendsto.comp (tendsto_sub_atTop_nat 1))
    simpa using h1.mul h2
  refine isQuasinilpotent_iff_tendsto_norm_pow_rpow.mpr <| squeeze_zero'
    (.of_forall fun _ ↦ by positivity) ?_ h_bound_tendsto
  filter_upwards [hg_ev, eventually_ge_atTop 2] with n hgn hn2
  have hn1 : 1 ≤ n - 1 := by omega
  have hstep : ‖a ^ n‖ ≤ M * ‖b ^ (n - 1)‖ := by
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    conv_lhs => rw [hn_eq]
    exact (hbound (n - 1)).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _))
  have hpow_g : ‖b ^ (n - 1)‖ = (g (n - 1)) ^ ((n - 1 : ℕ) : ℝ) := by
    have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (Real.rpow_inv_rpow (norm_nonneg _) hne).symm
  have hb_rpow : ‖b ^ (n - 1)‖ ^ (n : ℝ)⁻¹ =
      (g (n - 1)) ^ (((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹) := by
    rw [hpow_g, ← Real.rpow_mul (by positivity)]
  have hexp_ge : (1 / 2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹ := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [le_mul_inv_iff₀ hn_pos]
    have hnat : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ 2 * (n - 1))
    linarith
  have hg_rpow_le : (g (n - 1)) ^ (((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹) ≤
      (g (n - 1)) ^ (1 / 2 : ℝ) := by
    by_cases h0 : g (n - 1) = 0
    · have hexp_ne : ((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹ ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
          (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
      simp [h0, Real.zero_rpow hexp_ne]
    · have hpos : 0 < g (n - 1) := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      exact Real.rpow_le_rpow_of_exponent_ge hpos hgn hexp_ge
  calc ‖a ^ n‖ ^ (n : ℝ)⁻¹
      ≤ (M * ‖b ^ (n - 1)‖) ^ (n : ℝ)⁻¹ := by gcongr
    _ = M ^ (n : ℝ)⁻¹ * ‖b ^ (n - 1)‖ ^ (n : ℝ)⁻¹ := Real.mul_rpow hM.le (norm_nonneg _)
    _ ≤ M ^ (n : ℝ)⁻¹ * (g (n - 1)) ^ (1 / 2 : ℝ) := by
      gcongr; exact hb_rpow ▸ hg_rpow_le

omit [CompleteSpace A] in
private lemma isQuasinilpotent_mulOpposite_iff {a : A} :
    IsQuasinilpotent (MulOpposite.op a) ↔ IsQuasinilpotent a := by
  simp only [isQuasinilpotent_iff_tendsto_norm_pow_rpow]
  have hnorm : ∀ n : ℕ, ‖(MulOpposite.op a) ^ n‖ = ‖a ^ n‖ := fun n ↦ by
    rw [← MulOpposite.op_pow, MulOpposite.norm_op]
  simp only [hnorm]

omit [CompleteSpace A] in
private lemma isLeftGeneralizedDrazinInverseOf_mulOpposite_iff {a y : A} :
    IsLeftGeneralizedDrazinInverseOf (MulOpposite.op a) (MulOpposite.op y) ↔
      IsRightGeneralizedDrazinInverseOf a y := by
  simp only [isLeftGeneralizedDrazinInverseOf_iff, isRightGeneralizedDrazinInverseOf_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · apply MulOpposite.op_injective
    simpa only [MulOpposite.op_mul, MulOpposite.op_pow, mul_assoc] using h1
  · apply MulOpposite.op_injective
    simpa only [MulOpposite.op_mul, MulOpposite.op_pow] using h2
  · rw [← isQuasinilpotent_mulOpposite_iff]
    simpa only [MulOpposite.op_sub, MulOpposite.op_mul, mul_assoc] using h3
  · rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← mul_assoc, h1,
      ← MulOpposite.op_pow, ← MulOpposite.op_mul]
  · rw [← MulOpposite.op_pow, ← MulOpposite.op_mul, h2]
  · rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← mul_assoc, ← MulOpposite.op_sub,
      isQuasinilpotent_mulOpposite_iff]
    exact h3

omit [CompleteSpace A] in
private lemma isRightGeneralizedDrazinInverseOf_mulOpposite_iff {a x : A} :
    IsRightGeneralizedDrazinInverseOf (MulOpposite.op a) (MulOpposite.op x) ↔
      IsLeftGeneralizedDrazinInverseOf a x := by
  simp only [isLeftGeneralizedDrazinInverseOf_iff, isRightGeneralizedDrazinInverseOf_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · apply MulOpposite.op_injective
    simpa only [MulOpposite.op_mul, MulOpposite.op_pow, mul_assoc] using h1
  · apply MulOpposite.op_injective
    simpa only [MulOpposite.op_mul, MulOpposite.op_pow] using h2
  · rw [← isQuasinilpotent_mulOpposite_iff]
    simpa only [MulOpposite.op_sub, MulOpposite.op_mul, mul_assoc] using h3
  · rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← mul_assoc, h1,
      ← MulOpposite.op_pow, ← MulOpposite.op_mul]
  · rw [← MulOpposite.op_pow, ← MulOpposite.op_mul, h2]
  · rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← mul_assoc, ← MulOpposite.op_sub,
      isQuasinilpotent_mulOpposite_iff]
    exact h3

/-- Invertibility of the intertwining Neumann factor `1 - p * u * S_u` when `x` is a left
generalized Drazin inverse of `u` (`p = 1 - x * u`). -/
theorem isUnit_one_sub_defect_mul_left {u S_u x : A}
    (hSu_comm : ∀ z : A, Commute u z → Commute S_u z)
    (hx : IsLeftGeneralizedDrazinInverseOf u x) :
    IsUnit (1 - (1 - x * u) * u * S_u) := by
  let p : A := 1 - x * u
  have hcomm_u_xu : Commute u (x * u) := commute_mul_self_left hx.mul_self_left
  have hcomm_u_p : Commute u p := (Commute.one_right u).sub_right hcomm_u_xu
  have hcomm_Su_p : Commute S_u p := hSu_comm p hcomm_u_p
  have hcomm_u_Su : Commute u S_u := (hSu_comm u (Commute.refl u)).symm
  have hup_q : IsQuasinilpotent (u * p) := by
    have hup_eq : u * p = -(u * x * u - u) := by simp only [p]; noncomm_ring
    rw [hup_eq]
    exact hx.isQuasinilpotent.neg
  have hcomm_up_Su : Commute (u * p) S_u := hcomm_u_Su.mul_left hcomm_Su_p.symm
  have hpuSu_q : IsQuasinilpotent (p * u * S_u) := by
    rw [show p * u * S_u = (u * p) * S_u by rw [hcomm_u_p.eq]]
    exact hcomm_up_Su.isQuasinilpotent_mul_left hup_q
  exact hpuSu_q.isUnit_one_sub

/-- Invertibility of `1 - p * u * S_u` when `x` is a right generalized Drazin inverse of `u`
(`p = 1 - u * x`). -/
theorem isUnit_one_sub_defect_mul_right {u S_u x : A}
    (hSu_comm : ∀ z : A, Commute u z → Commute S_u z)
    (hx : IsRightGeneralizedDrazinInverseOf u x) :
    IsUnit (1 - (1 - u * x) * u * S_u) := by
  let p : A := 1 - u * x
  have hcomm_u_ux : Commute u (u * x) := commute_mul_self_right hx.mul_self_right
  have hcomm_u_p : Commute u p := (Commute.one_right u).sub_right hcomm_u_ux
  have hcomm_Su_p : Commute S_u p := hSu_comm p hcomm_u_p
  have hcomm_u_Su : Commute u S_u := (hSu_comm u (Commute.refl u)).symm
  have hpu_q : IsQuasinilpotent (u * p) := by
    have hup_eq : u * p = -(u * x * u - u) := by
      simp only [p]
      calc u * (1 - u * x) = u - u * (u * x) := by noncomm_ring
        _ = u - (u * x) * u := by rw [hcomm_u_ux.eq]
        _ = -(u * x * u - u) := by noncomm_ring
    rw [hup_eq]
    exact hx.isQuasinilpotent.neg
  have hcomm_up_Su : Commute (u * p) S_u := hcomm_u_Su.mul_left hcomm_Su_p.symm
  have hpuSu_q : IsQuasinilpotent (p * u * S_u) := by
    rw [show p * u * S_u = (u * p) * S_u by rw [hcomm_u_p.eq]]
    exact hcomm_up_Su.isQuasinilpotent_mul_left hpu_q
  exact hpuSu_q.isUnit_one_sub

/-- Abstract intertwining transfer of a left generalized Drazin inverse in a complete normed ring,
giving the explicit formula `(1 - P * p * Ring.inverse (1 - p * u * S_u) * Q) * S_v + P * x * Q`
with `p = 1 - x * u`. -/
theorem intertwining_leftGeneralizedDrazin_witness {u v P Q S_u S_v x : A}
    (hPu : P * u = v * P) (hQu : u * Q = Q * v)
    (hPSu : P * S_u = S_v * P) (hSuQ : S_u * Q = Q * S_v)
    (hSu_l : S_u * u = 1 - Q * P)
    (hSv_l : S_v * v = 1 - P * Q)
    (hSu_comm : ∀ z : A, Commute u z → Commute S_u z)
    (hx : IsLeftGeneralizedDrazinInverseOf u x) :
    let p := 1 - x * u
    let wInv := Ring.inverse (1 - p * u * S_u)
    IsLeftGeneralizedDrazinInverseOf v ((1 - P * p * wInv * Q) * S_v + P * x * Q) := by
  intro p wInv
  let w : A := 1 - p * u * S_u
  have hUnit : IsUnit w := isUnit_one_sub_defect_mul_left hSu_comm hx
  have hw_mul : w * wInv = 1 := Ring.mul_inverse_cancel w hUnit
  have hwInv_mul : wInv * w = 1 := Ring.inverse_mul_cancel w hUnit
  have hcomm_u_xu : Commute u (x * u) := commute_mul_self_left hx.mul_self_left
  have hcomm_u_p : Commute u p := (Commute.one_right u).sub_right hcomm_u_xu
  have hcomm_Su_p : Commute S_u p := hSu_comm p hcomm_u_p
  have hcomm_u_Su : Commute u S_u := (hSu_comm u (Commute.refl u)).symm
  have hQP_eq : Q * P = 1 - S_u * u := eq_sub_of_add_eq' (by rw [hSu_l, sub_add_cancel])
  have hQP_eq' : Q * P = 1 - u * S_u := by rw [hQP_eq, hcomm_u_Su.eq]
  have hcomm_QP_p : Commute (Q * P) p := by
    rw [hQP_eq]
    exact (Commute.one_left p).sub_left (hcomm_Su_p.mul_left hcomm_u_p)
  have hcomm_Su_QP : Commute S_u (Q * P) := by
    rw [hQP_eq]
    exact (Commute.one_right S_u).sub_right ((Commute.refl S_u).mul_right hcomm_u_Su.symm)
  have hcomm_u_w : Commute u w :=
    (Commute.one_right u).sub_right ((hcomm_u_p.mul_right (Commute.refl u)).mul_right hcomm_u_Su)
  have hcomm_p_w : Commute p w :=
    (Commute.one_right p).sub_right
      (((Commute.refl p).mul_right hcomm_u_p.symm).mul_right hcomm_Su_p.symm)
  have hcomm_Su_w : Commute S_u w :=
    (Commute.one_right S_u).sub_right
      ((hcomm_Su_p.mul_right hcomm_u_Su.symm).mul_right (Commute.refl S_u))
  have hcomm_QP_w : Commute (Q * P) w := by
    rw [hQP_eq]
    exact (Commute.one_left w).sub_left (hcomm_Su_w.mul_left hcomm_u_w)
  have hcomm_u_wInv : Commute u wInv := by
    change u * wInv = wInv * u
    calc u * wInv = wInv * w * u * wInv := by rw [hwInv_mul, one_mul]
      _ = wInv * (w * u) * wInv := by simp only [mul_assoc]
      _ = wInv * (u * w) * wInv := by rw [hcomm_u_w.symm.eq]
      _ = wInv * u * (w * wInv) := by simp only [mul_assoc]
      _ = wInv * u := by rw [hw_mul, mul_one]
  have hcomm_p_wInv : Commute p wInv := by
    change p * wInv = wInv * p
    calc p * wInv = wInv * w * p * wInv := by rw [hwInv_mul, one_mul]
      _ = wInv * (w * p) * wInv := by simp only [mul_assoc]
      _ = wInv * (p * w) * wInv := by rw [hcomm_p_w.symm.eq]
      _ = wInv * p * (w * wInv) := by simp only [mul_assoc]
      _ = wInv * p := by rw [hw_mul, mul_one]
  have hcomm_Su_wInv : Commute S_u wInv := by
    change S_u * wInv = wInv * S_u
    calc S_u * wInv = wInv * w * S_u * wInv := by rw [hwInv_mul, one_mul]
      _ = wInv * (w * S_u) * wInv := by simp only [mul_assoc]
      _ = wInv * (S_u * w) * wInv := by rw [hcomm_Su_w.symm.eq]
      _ = wInv * S_u * (w * wInv) := by simp only [mul_assoc]
      _ = wInv * S_u := by rw [hw_mul, mul_one]
  have hcomm_QP_wInv : Commute (Q * P) wInv := by
    rw [hQP_eq]
    exact (Commute.one_left wInv).sub_left (hcomm_Su_wInv.mul_left hcomm_u_wInv)
  have hp2 : p * p = p := hx.isIdempotentElem_one_sub_mul
  have hxp : x * p = 0 := hx.mul_one_sub_mul_eq_zero
  let y : A := (1 - P * p * wInv * Q) * S_v + P * x * Q
  have hp_w : p * (1 + wInv * (u * S_u)) = p * wInv := by
    have hp_calc : p * (1 + wInv * (u * S_u)) =
        wInv * (w * p + p * (u * S_u)) := by
      calc p * (1 + wInv * (u * S_u))
          = p + (p * wInv) * (u * S_u) := by noncomm_ring
        _ = (wInv * w) * p + wInv * p * (u * S_u) := by
          rw [hwInv_mul, one_mul, hcomm_p_wInv.eq]
        _ = wInv * (w * p + p * (u * S_u)) := by noncomm_ring
    have hinner : w * p + p * (u * S_u) = p := by
      have hupSu : Commute p (u * S_u) := hcomm_u_p.symm.mul_right hcomm_Su_p.symm
      calc (1 - p * u * S_u) * p + p * (u * S_u)
          = p - p * ((u * S_u) * p) + p * (u * S_u) := by noncomm_ring
        _ = p - (p * p) * (u * S_u) + p * (u * S_u) := by
          rw [← hupSu.eq, ← mul_assoc]
        _ = p := by rw [hp2]; noncomm_ring
    rw [hp_calc, hinner, ← hcomm_p_wInv.eq]
  have hyv : y * v = 1 - P * p * wInv * Q := by
    calc y * v = (1 - P * p * wInv * Q) * (S_v * v) + P * x * (Q * v) := by
          simp only [y, add_mul, mul_assoc]
      _ = (1 - P * p * wInv * Q) * (1 - P * Q) + P * (x * u) * Q := by
        rw [hSv_l, ← hQu]; simp only [mul_assoc]
      _ = 1 - P * p * wInv * Q - P * Q + P * p * wInv * (Q * P) * Q + P * (1 - p) * Q := by
        have hxu : x * u = 1 - p := by simp [p]
        rw [hxu]; noncomm_ring
      _ = 1 - P * p * wInv * Q + P * p * wInv * (1 - u * S_u) * Q - P * p * Q := by
        rw [hQP_eq']; noncomm_ring
      _ = 1 - P * (p * (1 + wInv * (u * S_u))) * Q := by noncomm_ring
      _ = 1 - P * p * wInv * Q := by rw [hp_w]; simp only [mul_assoc]
  have h1 : v * y * v = y * v ^ 2 := by
    calc v * y * v = v * (y * v) := mul_assoc _ _ _
      _ = v - (v * P) * p * wInv * Q := by rw [hyv]; noncomm_ring
      _ = v - P * (u * (p * wInv)) * Q := by rw [← hPu]; simp only [mul_assoc]
      _ = v - P * ((p * wInv) * u) * Q := by rw [(hcomm_u_p.mul_right hcomm_u_wInv).eq]
      _ = v - P * p * wInv * (u * Q) := by simp only [mul_assoc]
      _ = v - P * p * wInv * (Q * v) := by rw [hQu]
      _ = (1 - P * p * wInv * Q) * v := by noncomm_ring
      _ = (y * v) * v := by rw [hyv]
      _ = y * v ^ 2 := by rw [sq, mul_assoc]
  have hcomm_Sv : S_v * (1 - P * p * wInv * Q) = (1 - P * p * wInv * Q) * S_v := by
    have hmove : S_v * (P * p * wInv * Q) = (P * p * wInv * Q) * S_v := by
      calc S_v * (P * p * wInv * Q)
          = (S_v * P) * p * wInv * Q := by simp only [mul_assoc]
        _ = P * (S_u * p) * wInv * Q := by rw [← hPSu]; simp only [mul_assoc]
        _ = P * p * (S_u * wInv) * Q := by rw [hcomm_Su_p.eq]; simp only [mul_assoc]
        _ = P * p * wInv * (S_u * Q) := by rw [hcomm_Su_wInv.eq]; simp only [mul_assoc]
        _ = (P * p * wInv * Q) * S_v := by rw [hSuQ]; simp only [mul_assoc]
    rw [mul_sub, sub_mul, mul_one, one_mul, hmove]
  have hPxQ_zero : (P * x * Q) * (P * p * wInv * Q) = 0 := by
    calc (P * x * Q) * (P * p * wInv * Q)
        = P * x * ((Q * P) * p) * wInv * Q := by simp only [mul_assoc]
      _ = P * (x * p) * (Q * P) * wInv * Q := by rw [hcomm_QP_p.eq]; simp only [mul_assoc]
      _ = 0 := by rw [hxp]; noncomm_ring
  have hidem : (P * p * wInv * Q) * (P * p * wInv * Q) = P * p * wInv * Q := by
    have hinner : p * wInv * (Q * P) * p * wInv = p * wInv := by
      have hpw : p * (1 - u * S_u) = p * (1 - p * u * S_u) := by
        calc p * (1 - u * S_u) = p - p * u * S_u := by noncomm_ring
          _ = p - (p * p) * u * S_u := by rw [hp2]
          _ = p * (1 - p * u * S_u) := by noncomm_ring
      calc p * wInv * (Q * P) * p * wInv
          = p * (wInv * ((1 - u * S_u) * p)) * wInv := by rw [hQP_eq']; simp only [mul_assoc]
        _ = p * (wInv * (p * (1 - u * S_u))) * wInv := by
          rw [((Commute.one_left p).sub_left (hcomm_u_p.mul_left hcomm_Su_p)).symm.eq]
        _ = p * (wInv * (p * (1 - p * u * S_u))) * wInv := by rw [hpw]
        _ = p * ((wInv * p) * (1 - p * u * S_u)) * wInv := by simp only [mul_assoc]
        _ = p * ((p * wInv) * (1 - p * u * S_u)) * wInv := by rw [← hcomm_p_wInv.eq]
        _ = p * (p * (wInv * w)) * wInv := by simp only [w, mul_assoc]
        _ = (p * p) * wInv := by rw [hwInv_mul, mul_one, mul_assoc]
        _ = p * wInv := by rw [hp2]
    calc (P * p * wInv * Q) * (P * p * wInv * Q)
        = P * (p * wInv * (Q * P) * p * wInv) * Q := by simp only [mul_assoc]
      _ = P * (p * wInv) * Q := by rw [hinner]
      _ = P * p * wInv * Q := by simp only [mul_assoc]
  have h2 : y ^ 2 * v = y := by
    calc y ^ 2 * v = y * (y * v) := by rw [sq, mul_assoc]
      _ = ((1 - P * p * wInv * Q) * S_v + P * x * Q) * (1 - P * p * wInv * Q) := by rw [hyv]
      _ = (1 - P * p * wInv * Q) * (S_v * (1 - P * p * wInv * Q)) +
          P * x * Q - (P * x * Q) * (P * p * wInv * Q) := by noncomm_ring
      _ = ((1 - P * p * wInv * Q) * (1 - P * p * wInv * Q)) * S_v + P * x * Q := by
        rw [hcomm_Sv, hPxQ_zero, sub_zero, ← mul_assoc (1 - P * p * wInv * Q)]
      _ = (1 - P * p * wInv * Q) * S_v + P * x * Q := by
        have h1sub : (1 - P * p * wInv * Q) * (1 - P * p * wInv * Q) = 1 - P * p * wInv * Q := by
          calc (1 - P * p * wInv * Q) * (1 - P * p * wInv * Q)
              = 1 - P * p * wInv * Q - P * p * wInv * Q +
                (P * p * wInv * Q) * (P * p * wInv * Q) := by noncomm_ring
            _ = 1 - P * p * wInv * Q := by rw [hidem]; noncomm_ring
        rw [h1sub]
  have h3 : IsQuasinilpotent (v * y * v - v) := by
    have hdiff : v * y * v - v = - (P * (u * p * wInv) * Q) := by
      calc v * y * v - v = v * (y * v) - v := by rw [mul_assoc]
        _ = v * (1 - P * p * wInv * Q) - v := by rw [hyv]
        _ = - ((v * P) * p * wInv * Q) := by noncomm_ring
        _ = - (P * (u * p * wInv) * Q) := by rw [← hPu]; simp only [mul_assoc]
    rw [hdiff]
    have hup_q : IsQuasinilpotent (u * p) := by
      have hup_eq : u * p = -(u * x * u - u) := by simp only [p]; noncomm_ring
      rw [hup_eq]
      exact hx.isQuasinilpotent.neg
    let a₀ : A := u * p * wInv
    let d₀ : A := a₀ * (Q * P)
    have hcomm_up_Su : Commute (u * p) S_u := hcomm_u_Su.mul_left hcomm_Su_p.symm
    have hcomm_up_u : Commute (u * p) u := (Commute.refl u).mul_left hcomm_u_p.symm
    have hcomm_up_QP : Commute (u * p) (Q * P) := by
      rw [hQP_eq]
      exact (Commute.one_right (u * p)).sub_right (hcomm_up_Su.mul_right hcomm_up_u)
    have hcomm_up_wInvQP : Commute (u * p) (wInv * (Q * P)) :=
      (hcomm_u_wInv.mul_left hcomm_p_wInv).mul_right hcomm_up_QP
    have hd₀_q : IsQuasinilpotent d₀ := by
      have hd₀_eq : d₀ = (u * p) * (wInv * (Q * P)) := by simp only [d₀, a₀, mul_assoc]
      rw [hd₀_eq]
      exact hcomm_up_wInvQP.isQuasinilpotent_mul_left hup_q
    have hpow_form : ∀ k : ℕ, (- (P * a₀ * Q)) ^ (k + 1) =
        (-1 : A) ^ (k + 1) * (P * d₀ ^ k * a₀ * Q) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc (- (P * a₀ * Q)) ^ (k + 2)
            = (- (P * a₀ * Q)) ^ (k + 1) * (- (P * a₀ * Q)) := pow_succ _ (k + 1)
          _ = ((-1 : A) ^ (k + 1) * (P * d₀ ^ k * a₀ * Q)) * (- (P * a₀ * Q)) := by rw [ih]
          _ = ((-1 : A) ^ (k + 1) * (-1 : A)) * (P * d₀ ^ k * (a₀ * (Q * P)) * a₀ * Q) := by
            noncomm_ring
          _ = (-1 : A) ^ (k + 2) * (P * d₀ ^ (k + 1) * a₀ * Q) := by
            have hd₀_def : a₀ * (Q * P) = d₀ := rfl
            rw [← pow_succ (-1 : A) (k + 1), hd₀_def, mul_assoc P (d₀ ^ k) d₀, ← pow_succ d₀ k]
    refine isQuasinilpotent_of_norm_pow_succ_le hd₀_q (C := ‖P‖ * ‖a₀‖ * ‖Q‖) fun k ↦ ?_
    rw [hpow_form k]
    have hnorm_eq : ‖(-1 : A) ^ (k + 1) * (P * d₀ ^ k * a₀ * Q)‖ =
        ‖P * d₀ ^ k * a₀ * Q‖ := by
      rcases Nat.even_or_odd (k + 1) with he | ho
      · rw [he.neg_one_pow, one_mul]
      · rw [ho.neg_one_pow, neg_one_mul, norm_neg]
    calc ‖(-1 : A) ^ (k + 1) * (P * d₀ ^ k * a₀ * Q)‖
        = ‖P * d₀ ^ k * a₀ * Q‖ := hnorm_eq
      _ ≤ ‖P‖ * ‖d₀ ^ k‖ * ‖a₀‖ * ‖Q‖ := by
        calc ‖P * d₀ ^ k * a₀ * Q‖
            ≤ ‖P * d₀ ^ k * a₀‖ * ‖Q‖ := norm_mul_le _ _
          _ ≤ (‖P * d₀ ^ k‖ * ‖a₀‖) * ‖Q‖ := by gcongr; exact norm_mul_le _ _
          _ ≤ ((‖P‖ * ‖d₀ ^ k‖) * ‖a₀‖) * ‖Q‖ := by gcongr; exact norm_mul_le _ _
          _ = ‖P‖ * ‖d₀ ^ k‖ * ‖a₀‖ * ‖Q‖ := by ring
      _ = (‖P‖ * ‖a₀‖ * ‖Q‖) * ‖d₀ ^ k‖ := by ring
  exact isLeftGeneralizedDrazinInverseOf_iff.mpr ⟨h1, h2, h3⟩

/-- Abstract intertwining transfer of a right generalized Drazin inverse in a complete normed ring,
giving `(1 - P * p * Ring.inverse (1 - p * u * S_u) * Q) * S_v + P * x * Q` with `p = 1 - u * x`. -/
theorem intertwining_rightGeneralizedDrazin_witness {u v P Q S_u S_v x : A}
    (hPu : P * u = v * P) (hQu : u * Q = Q * v)
    (hPSu : P * S_u = S_v * P) (hSuQ : S_u * Q = Q * S_v)
    (hSu_r : u * S_u = 1 - Q * P)
    (hSv_r : v * S_v = 1 - P * Q)
    (hSu_comm : ∀ z : A, Commute u z → Commute S_u z)
    (hx : IsRightGeneralizedDrazinInverseOf u x) :
    let p := 1 - u * x
    let wInv := Ring.inverse (1 - p * u * S_u)
    IsRightGeneralizedDrazinInverseOf v ((1 - P * p * wInv * Q) * S_v + P * x * Q) := by
  intro p wInv
  have hop := intertwining_leftGeneralizedDrazin_witness (A := Aᵐᵒᵖ)
    (u := MulOpposite.op u) (v := MulOpposite.op v)
    (P := MulOpposite.op Q) (Q := MulOpposite.op P)
    (S_u := MulOpposite.op S_u) (S_v := MulOpposite.op S_v)
    (x := MulOpposite.op x)
    (by rw [← MulOpposite.op_mul, hQu, MulOpposite.op_mul])
    (by rw [← MulOpposite.op_mul, hPu, MulOpposite.op_mul])
    (by rw [← MulOpposite.op_mul, hSuQ, MulOpposite.op_mul])
    (by rw [← MulOpposite.op_mul, hPSu, MulOpposite.op_mul])
    (by rw [← MulOpposite.op_mul, hSu_r, MulOpposite.op_sub, MulOpposite.op_one,
      MulOpposite.op_mul])
    (by rw [← MulOpposite.op_mul, hSv_r, MulOpposite.op_sub, MulOpposite.op_one,
      MulOpposite.op_mul])
    (fun z hz ↦ by
      have hz' : Commute u z.unop := by
        change u * z.unop = z.unop * u
        apply MulOpposite.op_injective
        rw [MulOpposite.op_mul, MulOpposite.op_mul, MulOpposite.op_unop]
        exact hz.symm.eq
      have hs := hSu_comm z.unop hz'
      change MulOpposite.op S_u * z = z * MulOpposite.op S_u
      conv_lhs => rw [← MulOpposite.op_unop z, ← MulOpposite.op_mul]
      conv_rhs => rw [← MulOpposite.op_unop z, ← MulOpposite.op_mul]
      rw [hs.eq])
    (isLeftGeneralizedDrazinInverseOf_mulOpposite_iff.mpr hx)
  have hcomm_u_ux : Commute u (u * x) := commute_mul_self_right hx.mul_self_right
  have hcomm_u_p : Commute u p := (Commute.one_right u).sub_right hcomm_u_ux
  have hcomm_Su_p : Commute S_u p := hSu_comm p hcomm_u_p
  have hcomm_u_Su : Commute u S_u := (hSu_comm u (Commute.refl u)).symm
  have hcomm_u_w : Commute u (1 - p * u * S_u) :=
    (Commute.one_right u).sub_right ((hcomm_u_p.mul_right (Commute.refl u)).mul_right hcomm_u_Su)
  have hcomm_p_w : Commute p (1 - p * u * S_u) :=
    (Commute.one_right p).sub_right
      (((Commute.refl p).mul_right hcomm_u_p.symm).mul_right hcomm_Su_p.symm)
  have hcomm_Su_w : Commute S_u (1 - p * u * S_u) :=
    (Commute.one_right S_u).sub_right
      ((hcomm_Su_p.mul_right hcomm_u_Su.symm).mul_right (Commute.refl S_u))
  have hUnit : IsUnit (1 - p * u * S_u) := isUnit_one_sub_defect_mul_right hSu_comm hx
  have hw_mul : (1 - p * u * S_u) * wInv = 1 := Ring.mul_inverse_cancel _ hUnit
  have hwInv_mul : wInv * (1 - p * u * S_u) = 1 := Ring.inverse_mul_cancel _ hUnit
  have hcomm_p_wInv : Commute p wInv := by
    change p * wInv = wInv * p
    calc p * wInv = wInv * (1 - p * u * S_u) * p * wInv := by rw [hwInv_mul, one_mul]
      _ = wInv * ((1 - p * u * S_u) * p) * wInv := by simp only [mul_assoc]
      _ = wInv * (p * (1 - p * u * S_u)) * wInv := by rw [hcomm_p_w.symm.eq]
      _ = wInv * p * ((1 - p * u * S_u) * wInv) := by simp only [mul_assoc]
      _ = wInv * p := by rw [hw_mul, mul_one]
  have hcomm_Su_wInv : Commute S_u wInv := by
    change S_u * wInv = wInv * S_u
    calc S_u * wInv = wInv * (1 - p * u * S_u) * S_u * wInv := by rw [hwInv_mul, one_mul]
      _ = wInv * ((1 - p * u * S_u) * S_u) * wInv := by simp only [mul_assoc]
      _ = wInv * (S_u * (1 - p * u * S_u)) * wInv := by rw [hcomm_Su_w.symm.eq]
      _ = wInv * S_u * ((1 - p * u * S_u) * wInv) := by simp only [mul_assoc]
      _ = wInv * S_u := by rw [hw_mul, mul_one]
  have hw_op : 1 - (1 - MulOpposite.op x * MulOpposite.op u) * MulOpposite.op u *
      MulOpposite.op S_u = MulOpposite.op (1 - p * u * S_u) := by
    have hswap : p * u * S_u = S_u * u * p := by
      calc p * u * S_u = u * p * S_u := by rw [hcomm_u_p.eq]
        _ = u * (p * S_u) := mul_assoc _ _ _
        _ = u * (S_u * p) := by rw [hcomm_Su_p.symm.eq]
        _ = (u * S_u) * p := (mul_assoc _ _ _).symm
        _ = (S_u * u) * p := by rw [hcomm_u_Su.eq]
    rw [hswap]
    simp only [p, MulOpposite.op_sub, MulOpposite.op_one, MulOpposite.op_mul, mul_assoc]
  have hinv_op : Ring.inverse (MulOpposite.op (1 - p * u * S_u)) = MulOpposite.op wInv := by
    have hUnit_op : IsUnit (MulOpposite.op (1 - p * u * S_u)) :=
      ⟨⟨MulOpposite.op (1 - p * u * S_u), MulOpposite.op wInv,
        by rw [← MulOpposite.op_mul, hwInv_mul, MulOpposite.op_one],
        by rw [← MulOpposite.op_mul, hw_mul, MulOpposite.op_one]⟩, rfl⟩
    calc Ring.inverse (MulOpposite.op (1 - p * u * S_u))
        = Ring.inverse (MulOpposite.op (1 - p * u * S_u)) *
            (MulOpposite.op (1 - p * u * S_u) * MulOpposite.op wInv) := by
          rw [← MulOpposite.op_mul, hwInv_mul, MulOpposite.op_one, mul_one]
      _ = (Ring.inverse (MulOpposite.op (1 - p * u * S_u)) *
            MulOpposite.op (1 - p * u * S_u)) * MulOpposite.op wInv := (mul_assoc _ _ _).symm
      _ = MulOpposite.op wInv := by rw [Ring.inverse_mul_cancel _ hUnit_op, one_mul]
  have hcomm_Sv : S_v * (1 - P * p * wInv * Q) = (1 - P * p * wInv * Q) * S_v := by
    have hmove : S_v * (P * p * wInv * Q) = (P * p * wInv * Q) * S_v := by
      calc S_v * (P * p * wInv * Q)
          = (S_v * P) * p * wInv * Q := by simp only [mul_assoc]
        _ = P * (S_u * p) * wInv * Q := by rw [← hPSu]; simp only [mul_assoc]
        _ = P * p * (S_u * wInv) * Q := by rw [hcomm_Su_p.eq]; simp only [mul_assoc]
        _ = P * p * wInv * (S_u * Q) := by rw [hcomm_Su_wInv.eq]; simp only [mul_assoc]
        _ = (P * p * wInv * Q) * S_v := by rw [hSuQ]; simp only [mul_assoc]
    rw [mul_sub, sub_mul, mul_one, one_mul, hmove]
  have hop_eq : MulOpposite.op ((1 - P * p * wInv * Q) * S_v + P * x * Q) =
      (1 - MulOpposite.op Q * (1 - MulOpposite.op x * MulOpposite.op u) *
        Ring.inverse (1 - (1 - MulOpposite.op x * MulOpposite.op u) *
          MulOpposite.op u * MulOpposite.op S_u) *
          MulOpposite.op P) * MulOpposite.op S_v +
        MulOpposite.op Q * MulOpposite.op x * MulOpposite.op P := by
    rw [hw_op, hinv_op, ← hcomm_Sv]
    have hp_op : 1 - MulOpposite.op x * MulOpposite.op u = MulOpposite.op p := by
      simp only [p, MulOpposite.op_sub, MulOpposite.op_one, MulOpposite.op_mul]
    rw [hp_op]
    simp only [MulOpposite.op_add, MulOpposite.op_mul, MulOpposite.op_sub, MulOpposite.op_one,
      mul_assoc, hcomm_p_wInv.eq]
  dsimp only at hop
  rw [← hop_eq] at hop
  exact isLeftGeneralizedDrazinInverseOf_mulOpposite_iff.mp hop

end BanachIntertwining

end Papers.arxiv_2504_18995

end
