module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorothee Henke, Henri Lefebvre, Martin
   Schmidt, and Johannes Thürauf, "On Coupling Constraints in Pessimistic Linear Bilevel
   Optimization", arXiv:2503.01563v3 (2026-05-07 revision), https://arxiv.org/abs/2503.01563.
   Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2503_01563.PenalizedCoupledDef

import Papers.arxiv_2503_01563.CramerVertex

/-!
# Rational Scaling and Polyhedral Cover Helpers for Coupled Optimistic Bilevel Problems

This module provides common-denominator integer scaling, integer dual certificate bounds, weak
duality slack bounds, and KKT-augmented polyhedral cover representations for rational
`CoupledOptimisticBilevel` instances in Section 3.2 of `arXiv:2503.01563v3`, proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2503_01563.commonDenom`, `Papers.arxiv_2503_01563.commonDenom_pos`,
  `Papers.arxiv_2503_01563.commonDenom_le_two_pow_bitSize`.
- `Papers.arxiv_2503_01563.scaleBilevelToInt`,
  `Papers.arxiv_2503_01563.scaleBilevelToInt_entry_bound`,
  `Papers.arxiv_2503_01563.scaleBilevelToInt_cast_eq`.
- `Papers.arxiv_2503_01563.exists_poly_int_dual_bound_of_ineq_real_rhs`,
  `Papers.arxiv_2503_01563.weak_duality_slack_bound`.
- `Papers.arxiv_2503_01563.polyMat`, `Papers.arxiv_2503_01563.polyRhs`,
  `Papers.arxiv_2503_01563.polyMat_rhs_entry_bound`,
  `Papers.arxiv_2503_01563.poly_mem_iff`, `Papers.arxiv_2503_01563.cramer_linear_obj_le`.

## Source correspondence

Anchored to `opt-w-cc-to-opt-wo-cc.tex` (`arXiv:2503.01563v3`,
2026-05-07):
- Theorem 3.4 (`opt-w-cc-to-opt-wo-cc.tex:12-38`): common-denominator scaling and dual/polyhedral
  cover helpers.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2503_01563

open scoped Matrix

section PolyhedralCover

/-- Product of all entry denominators across every matrix and vector of a rational
`CoupledOptimisticBilevel` instance. -/
@[expose] def commonDenom {ι_x ι_y μ_u μ_c μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c] [Fintype μ_l]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) : ℕ :=
  ratMatDenomProd P.G * ratVecDenomProd P.g * ratVecDenomProd P.c * ratVecDenomProd P.d *
    ratVecDenomProd P.f * ratMatDenomProd P.A * ratMatDenomProd P.B * ratVecDenomProd P.a *
    ratMatDenomProd P.C * ratMatDenomProd P.D * ratVecDenomProd P.b

lemma commonDenom_def {ι_x ι_y μ_u μ_c μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c] [Fintype μ_l]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) :
    commonDenom P =
      ratMatDenomProd P.G * ratVecDenomProd P.g * ratVecDenomProd P.c * ratVecDenomProd P.d *
        ratVecDenomProd P.f * ratMatDenomProd P.A * ratMatDenomProd P.B * ratVecDenomProd P.a *
        ratMatDenomProd P.C * ratMatDenomProd P.D * ratVecDenomProd P.b := rfl

lemma commonDenom_pos {ι_x ι_y μ_u μ_c μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c] [Fintype μ_l]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) : 0 < commonDenom P := by
  rw [commonDenom_def]
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (ratMatDenomProd_pos P.G) (ratVecDenomProd_pos P.g)) (ratVecDenomProd_pos P.c))
      (ratVecDenomProd_pos P.d)) (ratVecDenomProd_pos P.f)) (ratMatDenomProd_pos P.A))
      (ratMatDenomProd_pos P.B)) (ratVecDenomProd_pos P.a)) (ratMatDenomProd_pos P.C))
      (ratMatDenomProd_pos P.D)) (ratVecDenomProd_pos P.b)

lemma commonDenom_le_two_pow_bitSize {ι_x ι_y μ_u μ_c μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c] [Fintype μ_l]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) :
    commonDenom P ≤ 2 ^ P.bitSize := by
  rw [commonDenom_def]
  calc ratMatDenomProd P.G * ratVecDenomProd P.g * ratVecDenomProd P.c * ratVecDenomProd P.d *
        ratVecDenomProd P.f * ratMatDenomProd P.A * ratMatDenomProd P.B * ratVecDenomProd P.a *
        ratMatDenomProd P.C * ratMatDenomProd P.D * ratVecDenomProd P.b
      ≤ 2 ^ ratMatBitSize P.G * 2 ^ ratVecBitSize P.g * 2 ^ ratVecBitSize P.c *
          2 ^ ratVecBitSize P.d * 2 ^ ratVecBitSize P.f * 2 ^ ratMatBitSize P.A *
          2 ^ ratMatBitSize P.B * 2 ^ ratVecBitSize P.a * 2 ^ ratMatBitSize P.C *
          2 ^ ratMatBitSize P.D * 2 ^ ratVecBitSize P.b := by
        gcongr
        · exact ratMatDenomProd_le_two_pow_ratMatBitSize P.G
        · exact ratVecDenomProd_le_two_pow_ratVecBitSize P.g
        · exact ratVecDenomProd_le_two_pow_ratVecBitSize P.c
        · exact ratVecDenomProd_le_two_pow_ratVecBitSize P.d
        · exact ratVecDenomProd_le_two_pow_ratVecBitSize P.f
        · exact ratMatDenomProd_le_two_pow_ratMatBitSize P.A
        · exact ratMatDenomProd_le_two_pow_ratMatBitSize P.B
        · exact ratVecDenomProd_le_two_pow_ratVecBitSize P.a
        · exact ratMatDenomProd_le_two_pow_ratMatBitSize P.C
        · exact ratMatDenomProd_le_two_pow_ratMatBitSize P.D
        · exact ratVecDenomProd_le_two_pow_ratVecBitSize P.b
    _ = 2 ^ (ratMatBitSize P.G + ratVecBitSize P.g + ratVecBitSize P.c + ratVecBitSize P.d +
          ratVecBitSize P.f + ratMatBitSize P.A + ratMatBitSize P.B + ratVecBitSize P.a +
          ratMatBitSize P.C + ratMatBitSize P.D + ratVecBitSize P.b) := by
        simp only [← pow_add]
    _ ≤ 2 ^ P.bitSize := by
        rw [P.bitSize_def]; exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)

/-- Integer-scaled copy of a rational `CoupledOptimisticBilevel` problem obtained by multiplying
every entry by `commonDenom P`. -/
@[expose] def scaleBilevelToInt {ι_x ι_y μ_u μ_c μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c] [Fintype μ_l]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) :
    CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℤ :=
  P.map (scaleRatToInt (commonDenom P))

lemma scaleBilevelToInt_def {ι_x ι_y μ_u μ_c μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c] [Fintype μ_l]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) :
    scaleBilevelToInt P = P.map (scaleRatToInt (commonDenom P)) := rfl

lemma scaleBilevelToInt_entry_bound {ι_x ι_y μ_u μ_c μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c] [Fintype μ_l]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) :
    let B₀ := 2 ^ (2 * P.bitSize)
    (∀ i j, ((scaleBilevelToInt P).G i j).natAbs ≤ B₀) ∧
    (∀ i, ((scaleBilevelToInt P).g i).natAbs ≤ B₀) ∧
    (∀ i, ((scaleBilevelToInt P).c i).natAbs ≤ B₀) ∧
    (∀ j, ((scaleBilevelToInt P).d j).natAbs ≤ B₀) ∧
    (∀ j, ((scaleBilevelToInt P).f j).natAbs ≤ B₀) ∧
    (∀ i j, ((scaleBilevelToInt P).A i j).natAbs ≤ B₀) ∧
    (∀ i j, ((scaleBilevelToInt P).B i j).natAbs ≤ B₀) ∧
    (∀ i, ((scaleBilevelToInt P).a i).natAbs ≤ B₀) ∧
    (∀ i j, ((scaleBilevelToInt P).C i j).natAbs ≤ B₀) ∧
    (∀ i j, ((scaleBilevelToInt P).D i j).natAbs ≤ B₀) ∧
    (∀ i, ((scaleBilevelToInt P).b i).natAbs ≤ B₀) := by
  have hQ := commonDenom_le_two_pow_bitSize P
  have hbnd {q : ℚ} (hq : ratEntryBitSize q ≤ P.bitSize) :
      (scaleRatToInt (commonDenom P) q).natAbs ≤ 2 ^ (2 * P.bitSize) := by
    calc (scaleRatToInt (commonDenom P) q).natAbs
        ≤ 2 ^ ratEntryBitSize q * commonDenom P := natAbs_scaleRatToInt_le_two_pow_mul _ _
      _ ≤ 2 ^ P.bitSize * 2 ^ P.bitSize :=
          Nat.mul_le_mul (Nat.pow_le_pow_right Nat.zero_lt_two hq) hQ
      _ = 2 ^ (2 * P.bitSize) := by rw [← pow_add, two_mul]
  have hPdef := P.bitSize_def
  refine ⟨fun i j ↦ hbnd ?_, fun i ↦ hbnd ?_, fun i ↦ hbnd ?_, fun j ↦ hbnd ?_, fun j ↦ hbnd ?_,
    fun i j ↦ hbnd ?_, fun i j ↦ hbnd ?_, fun i ↦ hbnd ?_, fun i j ↦ hbnd ?_, fun i j ↦ hbnd ?_,
    fun i ↦ hbnd ?_⟩
  all_goals
    first
    | exact (ratEntryBitSize_le_ratMatBitSize _ _ _).trans (by omega)
    | exact (ratEntryBitSize_le_ratVecBitSize _ _).trans (by omega)

lemma scaleBilevelToInt_cast_eq {ι_x ι_y μ_u μ_c μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c] [Fintype μ_l]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) :
    let Q := (commonDenom P : ℝ)
    (scaleBilevelToInt P).G.map (Int.cast : ℤ → ℝ) = Q • P.toReal.G ∧
    (fun i ↦ ((scaleBilevelToInt P).g i : ℝ)) = Q • P.toReal.g ∧
    (fun i ↦ ((scaleBilevelToInt P).c i : ℝ)) = Q • P.toReal.c ∧
    (fun j ↦ ((scaleBilevelToInt P).d j : ℝ)) = Q • P.toReal.d ∧
    (fun j ↦ ((scaleBilevelToInt P).f j : ℝ)) = Q • P.toReal.f ∧
    (scaleBilevelToInt P).A.map (Int.cast : ℤ → ℝ) = Q • P.toReal.A ∧
    (scaleBilevelToInt P).B.map (Int.cast : ℤ → ℝ) = Q • P.toReal.B ∧
    (fun i ↦ ((scaleBilevelToInt P).a i : ℝ)) = Q • P.toReal.a ∧
    (scaleBilevelToInt P).C.map (Int.cast : ℤ → ℝ) = Q • P.toReal.C ∧
    (scaleBilevelToInt P).D.map (Int.cast : ℤ → ℝ) = Q • P.toReal.D ∧
    (fun i ↦ ((scaleBilevelToInt P).b i : ℝ)) = Q • P.toReal.b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    ext
    rw [CoupledOptimisticBilevel.toReal_def]
    simp only [scaleBilevelToInt, CoupledOptimisticBilevel.map_G, CoupledOptimisticBilevel.map_g,
      CoupledOptimisticBilevel.map_c, CoupledOptimisticBilevel.map_d,
      CoupledOptimisticBilevel.map_f, CoupledOptimisticBilevel.map_A,
      CoupledOptimisticBilevel.map_B, CoupledOptimisticBilevel.map_a,
      CoupledOptimisticBilevel.map_C, CoupledOptimisticBilevel.map_D,
      CoupledOptimisticBilevel.map_b, Matrix.map_apply, Matrix.smul_apply, Pi.smul_apply,
      smul_eq_mul]
    exact cast_scaleRatToInt (by
      rw [commonDenom_def]
      repeat' first
        | exact dvd_mul_of_dvd_right (den_dvd_ratMatDenomProd _ _ _) _
        | exact dvd_mul_of_dvd_right (den_dvd_ratVecDenomProd _ _) _
        | exact den_dvd_ratMatDenomProd _ _ _
        | apply dvd_mul_of_dvd_left)

lemma exists_poly_int_dual_bound_of_ineq_real_rhs {R_idx V_idx : Type*}
    [Fintype R_idx] [Fintype V_idx] {M_Z : Matrix R_idx V_idx ℤ} {r : R_idx → ℝ}
    {c_Z : V_idx → ℤ} {δ : ℝ} {B : ℕ}
    (hB : 1 ≤ B) (hM : ∀ i j, (M_Z i j).natAbs ≤ B) (hc : ∀ j, (c_Z j).natAbs ≤ B)
    (hfeas : ∃ z : V_idx → ℝ, r ≤ M_Z.map (Int.cast : ℤ → ℝ) *ᵥ z)
    (hbdd : ∀ z : V_idx → ℝ,
      r ≤ M_Z.map (Int.cast : ℤ → ℝ) *ᵥ z → δ ≤ (fun j ↦ (c_Z j : ℝ)) ⬝ᵥ z) :
    ∃ (z_opt : V_idx → ℝ) (u_opt : R_idx → ℝ),
      r ≤ M_Z.map (Int.cast : ℤ → ℝ) *ᵥ z_opt ∧
      (∀ z : V_idx → ℝ, r ≤ M_Z.map (Int.cast : ℤ → ℝ) *ᵥ z →
        (fun j ↦ (c_Z j : ℝ)) ⬝ᵥ z_opt ≤ (fun j ↦ (c_Z j : ℝ)) ⬝ᵥ z) ∧
      (M_Z.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ u_opt = (fun j ↦ (c_Z j : ℝ)) ∧
      (∀ i : R_idx, 0 ≤ u_opt i ∧
        u_opt i ≤ (2 ^ (Fintype.card V_idx ^ 2) * B ^ Fintype.card V_idx : ℕ)) ∧
      r ⬝ᵥ u_opt = (fun j ↦ (c_Z j : ℝ)) ⬝ᵥ z_opt := by
  obtain ⟨z_opt, u_opt, hz_feas, hz_min, hu_basic, hstrong⟩ :=
    exists_basic_dual_certificate_of_ineq_bddBelow hfeas hbdd
  have hu_mul := hu_basic.isPrimalFeasible.mulVec_eq
  have hMT : (M_Z.map (Int.cast : ℤ → ℝ))ᵀ = M_Zᵀ.map (Int.cast : ℤ → ℝ) := by ext; simp
  rw [hMT] at hu_basic
  obtain ⟨q, p, _, hq1, hqB, hp, hu_eq, -, -⟩ :=
    exists_int_ratio_of_isBasicFeasible_int hB (fun j i ↦ hM i j) hc hu_basic
  refine ⟨z_opt, u_opt, hz_feas, hz_min, hu_mul, fun i ↦ ⟨?_, ?_⟩, hstrong⟩
  · rw [hu_eq i]; exact div_nonneg (Int.cast_nonneg_iff.mpr (hp i).1) (Nat.cast_nonneg q)
  · rw [hu_eq i]
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hq_pos]
    have hp_le : (p i : ℝ) ≤ (2 ^ (Fintype.card V_idx ^ 2) * B ^ Fintype.card V_idx : ℕ) := by
      have h1 : p i ≤ ((2 ^ (Fintype.card V_idx ^ 2) * B ^ Fintype.card V_idx : ℕ) : ℤ) := by
        have h2 := (hp i).2; omega
      exact_mod_cast h1
    have hq_ge : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    nlinarith [show (0 : ℝ) ≤ (2 ^ (Fintype.card V_idx ^ 2) * B ^ Fintype.card V_idx : ℕ) from
      Nat.cast_nonneg _]

lemma weak_duality_slack_bound {R₀ μ_c V_idx : Type*}
    [Fintype R₀] [Fintype μ_c] [Fintype V_idx]
    {M_Z : Matrix (R₀ ⊕ μ_c) V_idx ℤ} {r : R₀ ⊕ μ_c → ℝ} {c_Z : V_idx → ℤ}
    {z_opt z : V_idx → ℝ} {u_opt : R₀ ⊕ μ_c → ℝ} {Q₀ ε κ_R : ℝ}
    (hu_nonneg : ∀ k, 0 ≤ u_opt k)
    (hu_eq : (M_Z.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ u_opt = fun j ↦ (c_Z j : ℝ))
    (hstrong : r ⬝ᵥ u_opt = (fun j ↦ (c_Z j : ℝ)) ⬝ᵥ z_opt)
    (hz_base : ∀ i : R₀, r (.inl i) ≤ (M_Z.map (Int.cast : ℤ → ℝ) *ᵥ z) (.inl i))
    (hz_coupl : ∀ i : μ_c, r (.inr i) ≤ (M_Z.map (Int.cast : ℤ → ℝ) *ᵥ z) (.inr i) + Q₀ * ε)
    (hε : 0 ≤ ε) (hκ : ∑ i : μ_c, Q₀ * u_opt (.inr i) ≤ κ_R) :
    (fun j ↦ (c_Z j : ℝ)) ⬝ᵥ z_opt ≤ (fun j ↦ (c_Z j : ℝ)) ⬝ᵥ z + κ_R * ε := by
  let M_R : Matrix (R₀ ⊕ μ_c) V_idx ℝ := M_Z.map (Int.cast : ℤ → ℝ)
  have h1 : r ⬝ᵥ u_opt ≤ (M_R *ᵥ z) ⬝ᵥ u_opt + (∑ i : μ_c, Q₀ * u_opt (.inr i)) * ε := by
    simp only [dotProduct, Fintype.sum_sum_type, Finset.sum_mul, add_assoc]
    refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) ?_
    · exact mul_le_mul_of_nonneg_right (hz_base i) (hu_nonneg (.inl i))
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hmul := mul_le_mul_of_nonneg_right (hz_coupl i) (hu_nonneg (.inr i))
      linarith
  have h2 : (M_R *ᵥ z) ⬝ᵥ u_opt = (fun j ↦ (c_Z j : ℝ)) ⬝ᵥ z := by
    rw [dotProduct_comm (M_R *ᵥ z) u_opt, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    exact congrArg (· ⬝ᵥ z) hu_eq
  calc (fun j ↦ (c_Z j : ℝ)) ⬝ᵥ z_opt = r ⬝ᵥ u_opt := hstrong.symm
    _ ≤ (M_R *ᵥ z) ⬝ᵥ u_opt + (∑ i : μ_c, Q₀ * u_opt (.inr i)) * ε := h1
    _ ≤ (fun j ↦ (c_Z j : ℝ)) ⬝ᵥ z + κ_R * ε := by
        rw [h2]; linarith [mul_le_mul_of_nonneg_right hκ hε]

/-- Integer constraint matrix for a KKT-induced polyhedral piece indexed by an integer lower-level
dual multiplier `(q_u, p_u)`. -/
@[expose] def polyMat {ι_x ι_y μ_u μ_c μ_l : Type*} [Fintype μ_l]
    (PZ : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℤ) (q_u : ℕ) (p_u : μ_l → ℤ) :
    Matrix ((μ_u ⊕ μ_l) ⊕ Unit) (ι_x ⊕ ι_y) ℤ :=
  Matrix.of (Sum.elim
    (Sum.elim (fun k ↦ Sum.elim (PZ.G k) 0) (fun l ↦ Sum.elim (PZ.C l) (PZ.D l)))
    (fun _ ↦ Sum.elim (fun i ↦ -∑ l : μ_l, p_u l * PZ.C l i)
      (fun j ↦ -(q_u : ℤ) * PZ.f j)))

lemma polyMat_def {ι_x ι_y μ_u μ_c μ_l : Type*} [Fintype μ_l]
    (PZ : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℤ) (q_u : ℕ) (p_u : μ_l → ℤ) :
    polyMat PZ q_u p_u =
      Matrix.of (Sum.elim
        (Sum.elim (fun k ↦ Sum.elim (PZ.G k) 0) (fun l ↦ Sum.elim (PZ.C l) (PZ.D l)))
        (fun _ ↦ Sum.elim (fun i ↦ -∑ l : μ_l, p_u l * PZ.C l i)
          (fun j ↦ -(q_u : ℤ) * PZ.f j))) := rfl

/-- Integer right-hand side vector for a KKT-induced polyhedral piece indexed by `(q_u, p_u)`. -/
@[expose] def polyRhs {ι_x ι_y μ_u μ_c μ_l : Type*} [Fintype μ_l]
    (PZ : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℤ) (p_u : μ_l → ℤ) :
    (μ_u ⊕ μ_l) ⊕ Unit → ℤ :=
  Sum.elim (Sum.elim PZ.g PZ.b) (fun _ ↦ -∑ l : μ_l, p_u l * PZ.b l)

lemma polyRhs_def {ι_x ι_y μ_u μ_c μ_l : Type*} [Fintype μ_l]
    (PZ : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℤ) (p_u : μ_l → ℤ) :
    polyRhs PZ p_u = Sum.elim (Sum.elim PZ.g PZ.b) (fun _ ↦ -∑ l : μ_l, p_u l * PZ.b l) := rfl

lemma polyMat_rhs_entry_bound {ι_x ι_y μ_u μ_c μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c] [Fintype μ_l]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) {q_u : ℕ} {p_u : μ_l → ℤ}
    (hqD : q_u ≤ 2 ^ (Fintype.card ι_y ^ 2) * (2 ^ (2 * P.bitSize)) ^ Fintype.card ι_y)
    (hpD : ∀ l, (p_u l).natAbs ≤
      2 ^ (Fintype.card ι_y ^ 2) * (2 ^ (2 * P.bitSize)) ^ Fintype.card ι_y) :
    let B₀ := 2 ^ (2 * P.bitSize)
    let D₁ := 2 ^ (Fintype.card ι_y ^ 2) * B₀ ^ Fintype.card ι_y
    let B_u := (Fintype.card μ_l + 1) * D₁ * B₀
    (∀ r c, (polyMat (scaleBilevelToInt P) q_u p_u r c).natAbs ≤ B_u) ∧
    (∀ r, (polyRhs (scaleBilevelToInt P) p_u r).natAbs ≤ B_u) := by
  classical
  obtain ⟨hGZ_b, hgZ_b, _, _, hfZ_b, _, _, _, hCZ_b, hDZ_b, hbZ_b⟩ :=
    scaleBilevelToInt_entry_bound P
  have hD₁1 : 1 ≤ 2 ^ (Fintype.card ι_y ^ 2) * (2 ^ (2 * P.bitSize)) ^ Fintype.card ι_y :=
    Nat.mul_pos Nat.one_le_two_pow (Nat.pow_pos Nat.one_le_two_pow)
  have hmul1 : 1 ≤ (Fintype.card μ_l + 1) *
      (2 ^ (Fintype.card ι_y ^ 2) * (2 ^ (2 * P.bitSize)) ^ Fintype.card ι_y) :=
    Nat.mul_pos (Nat.succ_pos _) hD₁1
  have hB₀_le : 2 ^ (2 * P.bitSize) ≤
      (Fintype.card μ_l + 1) *
        (2 ^ (Fintype.card ι_y ^ 2) * (2 ^ (2 * P.bitSize)) ^ Fintype.card ι_y) *
        2 ^ (2 * P.bitSize) := Nat.le_mul_of_pos_left _ hmul1
  have hsum_bnd (v : μ_l → ℤ) (hv : ∀ l, (v l).natAbs ≤ 2 ^ (2 * P.bitSize)) :
      (∑ l : μ_l, p_u l * v l).natAbs ≤
        (Fintype.card μ_l + 1) *
          (2 ^ (Fintype.card ι_y ^ 2) * (2 ^ (2 * P.bitSize)) ^ Fintype.card ι_y) *
          2 ^ (2 * P.bitSize) := by
    calc (∑ l : μ_l, p_u l * v l).natAbs
        ≤ ∑ l : μ_l, (p_u l * v l).natAbs := by
          clear hqD hB₀_le
          induction (Finset.univ : Finset μ_l) using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
      _ = ∑ l : μ_l, (p_u l).natAbs * (v l).natAbs :=
          Finset.sum_congr rfl fun l _ ↦ Int.natAbs_mul _ _
      _ ≤ ∑ _ : μ_l, (2 ^ (Fintype.card ι_y ^ 2) * (2 ^ (2 * P.bitSize)) ^ Fintype.card ι_y) *
            2 ^ (2 * P.bitSize) :=
          Finset.sum_le_sum fun l _ ↦ Nat.mul_le_mul (hpD l) (hv l)
      _ = Fintype.card μ_l * ((2 ^ (Fintype.card ι_y ^ 2) *
            (2 ^ (2 * P.bitSize)) ^ Fintype.card ι_y) * 2 ^ (2 * P.bitSize)) := by simp
      _ ≤ _ := by
          rw [← mul_assoc]
          gcongr
          exact Nat.le_succ _
  refine ⟨fun r c ↦ ?_, fun r ↦ ?_⟩
  · rcases r with (k | l) | _ <;> rcases c with i | j
    · exact (hGZ_b k i).trans hB₀_le
    · simp [polyMat]
    · exact (hCZ_b l i).trans hB₀_le
    · exact (hDZ_b l j).trans hB₀_le
    · simp only [polyMat, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, Int.natAbs_neg]
      exact hsum_bnd (fun l ↦ (scaleBilevelToInt P).C l i) fun l ↦ hCZ_b l i
    · simp only [polyMat, Matrix.of_apply, Sum.elim_inr, neg_mul, Int.natAbs_neg, Int.natAbs_mul,
        Int.natAbs_natCast]
      calc q_u * ((scaleBilevelToInt P).f j).natAbs
          ≤ (2 ^ (Fintype.card ι_y ^ 2) * (2 ^ (2 * P.bitSize)) ^ Fintype.card ι_y) *
              2 ^ (2 * P.bitSize) := Nat.mul_le_mul hqD (hfZ_b j)
        _ ≤ _ := by
            simp only [mul_assoc]
            exact Nat.le_mul_of_pos_left _ (Nat.succ_pos (Fintype.card μ_l))
  · rcases r with (k | l) | _
    · exact (hgZ_b k).trans hB₀_le
    · exact (hbZ_b l).trans hB₀_le
    · simp only [polyRhs, Sum.elim_inr, Int.natAbs_neg]
      exact hsum_bnd (scaleBilevelToInt P).b hbZ_b

lemma poly_mem_iff {ι_x ι_y μ_u μ_c μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c] [Fintype μ_l]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ)
    {u : μ_l → ℝ} {q_u : ℕ} {p_u : μ_l → ℤ}
    (hq1 : 1 ≤ q_u) (hu_eq : ∀ l, u l = (p_u l : ℝ) / (q_u : ℝ))
    (x : ι_x → ℝ) (y : ι_y → ℝ) :
    (fun r ↦ (polyRhs (scaleBilevelToInt P) p_u r : ℝ)) ≤
      (polyMat (scaleBilevelToInt P) q_u p_u).map (Int.cast : ℤ → ℝ) *ᵥ Sum.elim x y ↔
    x ∈ P.toReal.upperSet ∧ y ∈ P.toReal.lowerFeasible x ∧
      P.toReal.f ⬝ᵥ y ≤ (P.toReal.b - P.toReal.C *ᵥ x) ⬝ᵥ u := by
  let Q₀ := (commonDenom P : ℝ)
  have hQ₀_pos : (0 : ℝ) < Q₀ := Nat.cast_pos.mpr (commonDenom_pos P)
  have hq_pos : (0 : ℝ) < (q_u : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hGZ_c, hgZ_c, _, _, hfZ_c, _, _, _, hCZ_c, hDZ_c, hbZ_c⟩ :=
    scaleBilevelToInt_cast_eq P
  simp only [Pi.le_def, Pi.add_apply, Sum.forall, polyRhs, polyMat, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, Matrix.map_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero,
    Int.cast_neg, Int.cast_sum, Int.cast_mul, Int.cast_natCast, neg_mul,
    Finset.sum_neg_distrib, P.toReal.mem_upperSet_iff, P.toReal.mem_lowerFeasible_iff, Pi.sub_apply]
  refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨fun k ↦ ?_, fun l ↦ ?_, ?_⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨fun k ↦ ?_, fun l ↦ ?_⟩, fun _ ↦ ?_⟩⟩
  · have hk := h1 k
    have hGk : ∑ i : ι_x, ((scaleBilevelToInt P).G k i : ℝ) * x i = Q₀ * (P.toReal.G *ᵥ x) k := by
      have hrow (i) : ((scaleBilevelToInt P).G k i : ℝ) = Q₀ * P.toReal.G k i :=
        congrFun (congrFun hGZ_c k) i
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, hrow, mul_assoc]
    have hgk : ((scaleBilevelToInt P).g k : ℝ) = Q₀ * P.toReal.g k := congrFun hgZ_c k
    rw [hgk, hGk] at hk; exact le_of_mul_le_mul_left hk hQ₀_pos
  · have hl := h2 l
    have hCl : ∑ i : ι_x, ((scaleBilevelToInt P).C l i : ℝ) * x i = Q₀ * (P.toReal.C *ᵥ x) l := by
      have hrow (i) : ((scaleBilevelToInt P).C l i : ℝ) = Q₀ * P.toReal.C l i :=
        congrFun (congrFun hCZ_c l) i
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, hrow, mul_assoc]
    have hDl : ∑ j : ι_y, ((scaleBilevelToInt P).D l j : ℝ) * y j = Q₀ * (P.toReal.D *ᵥ y) l := by
      have hrow (j) : ((scaleBilevelToInt P).D l j : ℝ) = Q₀ * P.toReal.D l j :=
        congrFun (congrFun hDZ_c l) j
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, hrow, mul_assoc]
    have hbl : ((scaleBilevelToInt P).b l : ℝ) = Q₀ * P.toReal.b l := congrFun hbZ_c l
    rw [hbl, hCl, hDl, ← mul_add] at hl; exact le_of_mul_le_mul_left hl hQ₀_pos
  · have h3' := h3 ()
    have hsum_C : (∑ i : ι_x, (∑ l : μ_l, (p_u l : ℝ) * ((scaleBilevelToInt P).C l i : ℝ)) * x i) =
        Q₀ * ∑ l : μ_l, (p_u l : ℝ) * (P.toReal.C *ᵥ x) l := by
      simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hCl : ∑ i : ι_x, ((scaleBilevelToInt P).C l i : ℝ) * x i = Q₀ * (P.toReal.C *ᵥ x) l := by
        have hrow (i) : ((scaleBilevelToInt P).C l i : ℝ) = Q₀ * P.toReal.C l i :=
          congrFun (congrFun hCZ_c l) i
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, hrow, mul_assoc]
      calc ∑ i : ι_x, (p_u l : ℝ) * (((scaleBilevelToInt P).C l i : ℝ) * x i)
          = (p_u l : ℝ) * ∑ i : ι_x, ((scaleBilevelToInt P).C l i : ℝ) * x i :=
            (Finset.mul_sum _ _ _).symm
        _ = Q₀ * ((p_u l : ℝ) * (P.toReal.C *ᵥ x) l) := by rw [hCl]; ring
    have hsum_b : (∑ l : μ_l, (p_u l : ℝ) * ((scaleBilevelToInt P).b l : ℝ)) =
        Q₀ * ∑ l : μ_l, (p_u l : ℝ) * P.toReal.b l := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hbl : ((scaleBilevelToInt P).b l : ℝ) = Q₀ * P.toReal.b l := congrFun hbZ_c l
      rw [hbl]; ring
    have hsum_f : (∑ j : ι_y, (q_u : ℝ) * ((scaleBilevelToInt P).f j : ℝ) * y j) =
        Q₀ * ((q_u : ℝ) * (P.toReal.f ⬝ᵥ y)) := by
      have hf : ∑ j : ι_y, ((scaleBilevelToInt P).f j : ℝ) * y j = Q₀ * (P.toReal.f ⬝ᵥ y) := by
        have hrow (j) : ((scaleBilevelToInt P).f j : ℝ) = Q₀ * P.toReal.f j := congrFun hfZ_c j
        simp only [dotProduct, Finset.mul_sum, hrow, mul_assoc]
      calc ∑ j : ι_y, (q_u : ℝ) * ((scaleBilevelToInt P).f j : ℝ) * y j
          = (q_u : ℝ) * ∑ j : ι_y, ((scaleBilevelToInt P).f j : ℝ) * y j := by
            simp_rw [mul_assoc, ← Finset.mul_sum]
        _ = Q₀ * ((q_u : ℝ) * (P.toReal.f ⬝ᵥ y)) := by rw [hf]; ring
    rw [hsum_b, hsum_C, hsum_f] at h3'
    have hmul_q : Q₀ * ((q_u : ℝ) * (P.toReal.f ⬝ᵥ y)) ≤
        Q₀ * ∑ l : μ_l, (p_u l : ℝ) * (P.toReal.b l - (P.toReal.C *ᵥ x) l) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith
    have hq_ineq := le_of_mul_le_mul_left hmul_q hQ₀_pos
    rw [← le_div_iff₀' hq_pos, Finset.sum_div] at hq_ineq
    refine hq_ineq.trans_eq (Finset.sum_congr rfl fun l _ ↦ ?_)
    rw [hu_eq l]; simp only [Matrix.mulVec, dotProduct]; ring
  · have hGk : ∑ j : ι_x, ((scaleBilevelToInt P).G k j : ℝ) * x j = Q₀ * (P.toReal.G *ᵥ x) k := by
      have hrow (j) : ((scaleBilevelToInt P).G k j : ℝ) = Q₀ * P.toReal.G k j :=
        congrFun (congrFun hGZ_c k) j
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, hrow, mul_assoc]
    have hgk : ((scaleBilevelToInt P).g k : ℝ) = Q₀ * P.toReal.g k := congrFun hgZ_c k
    rw [hgk, hGk]; exact mul_le_mul_of_nonneg_left (h1 k) hQ₀_pos.le
  · have hCl : ∑ j : ι_x, ((scaleBilevelToInt P).C l j : ℝ) * x j = Q₀ * (P.toReal.C *ᵥ x) l := by
      have hrow (j) : ((scaleBilevelToInt P).C l j : ℝ) = Q₀ * P.toReal.C l j :=
        congrFun (congrFun hCZ_c l) j
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, hrow, mul_assoc]
    have hDl : ∑ j : ι_y, ((scaleBilevelToInt P).D l j : ℝ) * y j = Q₀ * (P.toReal.D *ᵥ y) l := by
      have hrow (j) : ((scaleBilevelToInt P).D l j : ℝ) = Q₀ * P.toReal.D l j :=
        congrFun (congrFun hDZ_c l) j
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, hrow, mul_assoc]
    have hbl : ((scaleBilevelToInt P).b l : ℝ) = Q₀ * P.toReal.b l := congrFun hbZ_c l
    rw [hbl, hCl, hDl, ← mul_add]; exact mul_le_mul_of_nonneg_left (h2 l) hQ₀_pos.le
  · have h3' : (q_u : ℝ) * (P.toReal.f ⬝ᵥ y) ≤
        ∑ l : μ_l, (p_u l : ℝ) * (P.toReal.b l - (P.toReal.C *ᵥ x) l) := by
      have h3'' : P.toReal.f ⬝ᵥ y ≤ (P.toReal.b - P.toReal.C *ᵥ x) ⬝ᵥ u := h3
      simp_rw [dotProduct, Pi.sub_apply, hu_eq, mul_div_assoc', ← Finset.sum_div,
        le_div_iff₀' hq_pos] at h3''
      exact h3''.trans_eq (Finset.sum_congr rfl fun l _ ↦ mul_comm _ _)
    have hsum_C : (∑ i : ι_x, (∑ l : μ_l, (p_u l : ℝ) * ((scaleBilevelToInt P).C l i : ℝ)) * x i) =
        Q₀ * ∑ l : μ_l, (p_u l : ℝ) * (P.toReal.C *ᵥ x) l := by
      simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hCl : ∑ i : ι_x, ((scaleBilevelToInt P).C l i : ℝ) * x i = Q₀ * (P.toReal.C *ᵥ x) l := by
        have hrow (i) : ((scaleBilevelToInt P).C l i : ℝ) = Q₀ * P.toReal.C l i :=
          congrFun (congrFun hCZ_c l) i
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, hrow, mul_assoc]
      calc ∑ i : ι_x, (p_u l : ℝ) * (((scaleBilevelToInt P).C l i : ℝ) * x i)
          = (p_u l : ℝ) * ∑ i : ι_x, ((scaleBilevelToInt P).C l i : ℝ) * x i :=
            (Finset.mul_sum _ _ _).symm
        _ = Q₀ * ((p_u l : ℝ) * (P.toReal.C *ᵥ x) l) := by rw [hCl]; ring
    have hsum_b : (∑ l : μ_l, (p_u l : ℝ) * ((scaleBilevelToInt P).b l : ℝ)) =
        Q₀ * ∑ l : μ_l, (p_u l : ℝ) * P.toReal.b l := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hbl : ((scaleBilevelToInt P).b l : ℝ) = Q₀ * P.toReal.b l := congrFun hbZ_c l
      rw [hbl]; ring
    have hsum_f : (∑ j : ι_y, (q_u : ℝ) * ((scaleBilevelToInt P).f j : ℝ) * y j) =
        Q₀ * ((q_u : ℝ) * (P.toReal.f ⬝ᵥ y)) := by
      have hf : ∑ j : ι_y, ((scaleBilevelToInt P).f j : ℝ) * y j = Q₀ * (P.toReal.f ⬝ᵥ y) := by
        have hrow (j) : ((scaleBilevelToInt P).f j : ℝ) = Q₀ * P.toReal.f j := congrFun hfZ_c j
        simp only [dotProduct, Finset.mul_sum, hrow, mul_assoc]
      calc ∑ j : ι_y, (q_u : ℝ) * ((scaleBilevelToInt P).f j : ℝ) * y j
          = (q_u : ℝ) * ∑ j : ι_y, ((scaleBilevelToInt P).f j : ℝ) * y j := by
            simp_rw [mul_assoc, ← Finset.mul_sum]
        _ = Q₀ * ((q_u : ℝ) * (P.toReal.f ⬝ᵥ y)) := by rw [hf]; ring
    rw [hsum_b, hsum_C, hsum_f]
    have hmul := mul_le_mul_of_nonneg_left h3' hQ₀_pos.le
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hmul
    linarith

lemma cramer_linear_obj_le {V_idx : Type*} [Fintype V_idx]
    {c_Z : V_idx → ℤ} {z : V_idx → ℝ} {q : ℕ} {p : V_idx → ℤ} {B C_v : ℕ}
    (hq1 : 1 ≤ q) (hc : ∀ w, (c_Z w).natAbs ≤ B) (hp : ∀ w, (p w).natAbs ≤ C_v)
    (hz : ∀ w, z w = (p w : ℝ) / (q : ℝ)) :
    |(fun w ↦ (c_Z w : ℝ)) ⬝ᵥ z| ≤ ((Fintype.card V_idx * B * C_v : ℕ) : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ge : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  calc |(fun w ↦ (c_Z w : ℝ)) ⬝ᵥ z|
      ≤ ∑ w : V_idx, |(c_Z w : ℝ) * z w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : V_idx, (B : ℝ) * (C_v : ℝ) := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        rw [hz w, abs_mul, abs_div, Nat.abs_cast]
        have hcw : |(c_Z w : ℝ)| ≤ (B : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hc w
        have hpw : |(p w : ℝ)| ≤ (C_v : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hp w
        have hdiv : |(p w : ℝ)| / (q : ℝ) ≤ (C_v : ℝ) :=
          (div_le_iff₀ hq_pos).mpr (by nlinarith [show (0 : ℝ) ≤ (C_v : ℝ) from Nat.cast_nonneg _])
        exact mul_le_mul hcw hdiv (div_nonneg (abs_nonneg _) hq_pos.le) (Nat.cast_nonneg _)
    _ = ((Fintype.card V_idx * B * C_v : ℕ) : ℝ) := by push_cast; simp [mul_assoc]

lemma lowerFeasible_scaled_iff {ι_x ι_y μ_u μ_c μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c] [Fintype μ_l]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ)
    (x : ι_x → ℝ) (y : ι_y → ℝ) :
    y ∈ P.toReal.lowerFeasible x ↔
      (fun i ↦ ((scaleBilevelToInt P).b i : ℝ)) ≤
        (scaleBilevelToInt P).C.map (Int.cast : ℤ → ℝ) *ᵥ x +
          (scaleBilevelToInt P).D.map (Int.cast : ℤ → ℝ) *ᵥ y := by
  have hQ₀_R_pos : (0 : ℝ) < (commonDenom P : ℝ) := Nat.cast_pos.mpr (commonDenom_pos P)
  obtain ⟨_, _, _, _, _, _, _, _, hCZ_c, hDZ_c, hbZ_c⟩ := scaleBilevelToInt_cast_eq P
  rw [P.toReal.mem_lowerFeasible_iff]
  simp only [Pi.le_def, Pi.add_apply, hbZ_c, hCZ_c, hDZ_c, Pi.smul_apply, Matrix.smul_mulVec,
    smul_eq_mul, ← mul_add]
  exact forall_congr' fun _ ↦ (mul_le_mul_iff_of_pos_left hQ₀_R_pos).symm

lemma coupling_scaled_iff {ι_x ι_y μ_u μ_c μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c] [Fintype μ_l]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ)
    (x : ι_x → ℝ) (y : ι_y → ℝ) :
    P.toReal.a ≤ P.toReal.A *ᵥ x + P.toReal.B *ᵥ y ↔
      (fun i ↦ ((scaleBilevelToInt P).a i : ℝ)) ≤
        (scaleBilevelToInt P).A.map (Int.cast : ℤ → ℝ) *ᵥ x +
          (scaleBilevelToInt P).B.map (Int.cast : ℤ → ℝ) *ᵥ y := by
  have hQ₀_R_pos : (0 : ℝ) < (commonDenom P : ℝ) := Nat.cast_pos.mpr (commonDenom_pos P)
  obtain ⟨_, _, _, _, _, hAZ_c, hBZ_c, haZ_c, _, _, _⟩ := scaleBilevelToInt_cast_eq P
  simp only [Pi.le_def, Pi.add_apply, haZ_c, hAZ_c, hBZ_c, Pi.smul_apply, Matrix.smul_mulVec,
    smul_eq_mul, ← mul_add]
  exact forall_congr' fun _ ↦ (mul_le_mul_iff_of_pos_left hQ₀_R_pos).symm

lemma scaled_dot_c {ι_x ι_y μ_u μ_c μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c] [Fintype μ_l]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) (x : ι_x → ℝ) :
    (fun i ↦ ((scaleBilevelToInt P).c i : ℝ)) ⬝ᵥ x = (commonDenom P : ℝ) * (P.toReal.c ⬝ᵥ x) := by
  obtain ⟨_, _, hcZ_c, _, _, _, _, _, _, _, _⟩ := scaleBilevelToInt_cast_eq P
  have hrow (i) : ((scaleBilevelToInt P).c i : ℝ) = (commonDenom P : ℝ) * P.toReal.c i :=
    congrFun hcZ_c i
  simp only [dotProduct, Finset.mul_sum, hrow, mul_assoc]

lemma scaled_dot_d {ι_x ι_y μ_u μ_c μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c] [Fintype μ_l]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) (y : ι_y → ℝ) :
    (fun j ↦ ((scaleBilevelToInt P).d j : ℝ)) ⬝ᵥ y = (commonDenom P : ℝ) * (P.toReal.d ⬝ᵥ y) := by
  obtain ⟨_, _, _, hdZ_c, _, _, _, _, _, _, _⟩ := scaleBilevelToInt_cast_eq P
  have hrow (j) : ((scaleBilevelToInt P).d j : ℝ) = (commonDenom P : ℝ) * P.toReal.d j :=
    congrFun hdZ_c j
  simp only [dotProduct, Finset.mul_sum, hrow, mul_assoc]

lemma scaled_dot_f {ι_x ι_y μ_u μ_c μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c] [Fintype μ_l]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) (y : ι_y → ℝ) :
    (fun j ↦ ((scaleBilevelToInt P).f j : ℝ)) ⬝ᵥ y = (commonDenom P : ℝ) * (P.toReal.f ⬝ᵥ y) := by
  obtain ⟨_, _, _, _, hfZ_c, _, _, _, _, _, _⟩ := scaleBilevelToInt_cast_eq P
  have hrow (j) : ((scaleBilevelToInt P).f j : ℝ) = (commonDenom P : ℝ) * P.toReal.f j :=
    congrFun hfZ_c j
  simp only [dotProduct, Finset.mul_sum, hrow, mul_assoc]

/-- Integer constraint matrix obtained by adjoining the coupling rows `(A, B)` to `polyMat`. -/
@[expose] def augPolyMat {ι_x ι_y μ_u μ_c μ_l : Type*} [Fintype μ_l]
    (PZ : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℤ) (q_u : ℕ) (p_u : μ_l → ℤ) :
    Matrix (((μ_u ⊕ μ_l) ⊕ Unit) ⊕ μ_c) (ι_x ⊕ ι_y) ℤ :=
  Matrix.of (Sum.elim (fun r ↦ polyMat PZ q_u p_u r)
    (fun i ↦ Sum.elim (PZ.A i) (PZ.B i)))

lemma augPolyMat_def {ι_x ι_y μ_u μ_c μ_l : Type*} [Fintype μ_l]
    (PZ : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℤ) (q_u : ℕ) (p_u : μ_l → ℤ) :
    augPolyMat PZ q_u p_u =
      Matrix.of (Sum.elim (fun r ↦ polyMat PZ q_u p_u r)
        (fun i ↦ Sum.elim (PZ.A i) (PZ.B i))) := rfl

/-- Integer right-hand side vector obtained by adjoining `a` to `polyRhs`. -/
@[expose] def augPolyRhs {ι_x ι_y μ_u μ_c μ_l : Type*} [Fintype μ_l]
    (PZ : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℤ) (p_u : μ_l → ℤ) :
    ((μ_u ⊕ μ_l) ⊕ Unit) ⊕ μ_c → ℤ :=
  Sum.elim (polyRhs PZ p_u) PZ.a

lemma augPolyRhs_def {ι_x ι_y μ_u μ_c μ_l : Type*} [Fintype μ_l]
    (PZ : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℤ) (p_u : μ_l → ℤ) :
    augPolyRhs PZ p_u = Sum.elim (polyRhs PZ p_u) PZ.a := rfl

lemma augPolyMat_rhs_entry_bound {ι_x ι_y μ_u μ_c μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c] [Fintype μ_l]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) {q_u : ℕ} {p_u : μ_l → ℤ}
    (hqD : q_u ≤ 2 ^ (Fintype.card ι_y ^ 2) * (2 ^ (2 * P.bitSize)) ^ Fintype.card ι_y)
    (hpD : ∀ l, (p_u l).natAbs ≤
      2 ^ (Fintype.card ι_y ^ 2) * (2 ^ (2 * P.bitSize)) ^ Fintype.card ι_y) :
    let B₀ := 2 ^ (2 * P.bitSize)
    let D₁ := 2 ^ (Fintype.card ι_y ^ 2) * B₀ ^ Fintype.card ι_y
    let B_u := (Fintype.card μ_l + 1) * D₁ * B₀
    (∀ r w, (augPolyMat (scaleBilevelToInt P) q_u p_u r w).natAbs ≤ B_u) ∧
    (∀ r, (augPolyRhs (scaleBilevelToInt P) p_u r).natAbs ≤ B_u) := by
  obtain ⟨_, _, _, _, _, hAZ_b, hBZ_b, haZ_b, _, _, _⟩ := scaleBilevelToInt_entry_bound P
  obtain ⟨hM_b, hr_b⟩ := polyMat_rhs_entry_bound P hqD hpD
  have hD₁1 : 1 ≤ 2 ^ (Fintype.card ι_y ^ 2) * (2 ^ (2 * P.bitSize)) ^ Fintype.card ι_y :=
    Nat.mul_pos Nat.one_le_two_pow (Nat.pow_pos Nat.one_le_two_pow)
  have hB₀_le_Bu : 2 ^ (2 * P.bitSize) ≤
      (Fintype.card μ_l + 1) *
        (2 ^ (Fintype.card ι_y ^ 2) * (2 ^ (2 * P.bitSize)) ^ Fintype.card ι_y) *
        2 ^ (2 * P.bitSize) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) hD₁1)
  refine ⟨fun r w ↦ ?_, fun r ↦ ?_⟩
  · rcases r with r | i
    · exact hM_b r w
    · rcases w with j | k
      · exact (hAZ_b i j).trans hB₀_le_Bu
      · exact (hBZ_b i k).trans hB₀_le_Bu
  · rcases r with r | i
    · exact hr_b r
    · exact (haZ_b i).trans hB₀_le_Bu

/-- Scaled integer objective vector `(c, d)` on `ι_x ⊕ ι_y`. -/
@[expose] def cdVec {ι_x ι_y μ_u μ_c μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c] [Fintype μ_l]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) : ι_x ⊕ ι_y → ℤ :=
  Sum.elim (scaleBilevelToInt P).c (scaleBilevelToInt P).d

lemma cdVec_def {ι_x ι_y μ_u μ_c μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c] [Fintype μ_l]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) :
    cdVec P = Sum.elim (scaleBilevelToInt P).c (scaleBilevelToInt P).d := rfl

lemma cdVec_natAbs_le {ι_x ι_y μ_u μ_c μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c] [Fintype μ_l]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) (w : ι_x ⊕ ι_y) :
    (cdVec P w).natAbs ≤
      (Fintype.card μ_l + 1) *
        (2 ^ (Fintype.card ι_y ^ 2) * (2 ^ (2 * P.bitSize)) ^ Fintype.card ι_y) *
        2 ^ (2 * P.bitSize) := by
  obtain ⟨_, _, hcZ_b, hdZ_b, _, _, _, _, _, _, _⟩ := scaleBilevelToInt_entry_bound P
  have h1 : 1 ≤ 2 ^ (Fintype.card ι_y ^ 2) * (2 ^ (2 * P.bitSize)) ^ Fintype.card ι_y :=
    Nat.mul_pos Nat.one_le_two_pow (Nat.pow_pos Nat.one_le_two_pow)
  have hle : 2 ^ (2 * P.bitSize) ≤
      (Fintype.card μ_l + 1) *
        (2 ^ (Fintype.card ι_y ^ 2) * (2 ^ (2 * P.bitSize)) ^ Fintype.card ι_y) *
        2 ^ (2 * P.bitSize) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) h1)
  rcases w with i | j
  · exact (hcZ_b i).trans hle
  · exact (hdZ_b j).trans hle

lemma cdVec_dotProduct {ι_x ι_y μ_u μ_c μ_l : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype μ_u] [Fintype μ_c] [Fintype μ_l]
    (P : CoupledOptimisticBilevel ι_x ι_y μ_u μ_c μ_l ℚ) (z : ι_x ⊕ ι_y → ℝ) :
    (fun w ↦ (cdVec P w : ℝ)) ⬝ᵥ z =
      (commonDenom P : ℝ) *
        (P.toReal.c ⬝ᵥ (fun j ↦ z (.inl j)) + P.toReal.d ⬝ᵥ (fun k ↦ z (.inr k))) := by
  rw [mul_add, ← scaled_dot_c, ← scaled_dot_d]
  simp [cdVec, dotProduct, Fintype.sum_sum_type]

end PolyhedralCover

end Papers.arxiv_2503_01563

end
