module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Geißler, Tobias Winkler, "Weighted
   Automata for Exact Inference in Discrete Probabilistic Programs", arXiv:2509.15074,
   https://arxiv.org/abs/2509.15074. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15074.WeightedAutomata
public import Mathlib.Data.Matrix.Block
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Block-Matrix Kleene Star Identities and Power Series Substitution

This module provides the algebraic engine underlying Section 4 of Geißler & Winkler
(`arXiv:2509.15074`):

* Least pre-fixed-point theorems (`matStar_le_of_le`, `matStar_mul_le_of_le`) for matrix Kleene
  stars over `MvPowerSeries V ℝ≥0∞`.
* Block-diagonal (`matStar_blockDiag`), block upper-triangular (`matStar_blockUpperTriangular`,
  Kuich 1997 Theorem 4.6), and Schur-complement (`matStar_block_topLeft`) Kleene star identities.
* Simultaneous variable substitution `substVar X g f` over `MvPowerSeries V ℝ≥0∞` together with its
  ω-continuous semiring homomorphism properties, mass preservation, and specializations (`g = 1`,
  `g = 0`, `g = Y · X`).
-/

public section

namespace Papers.arxiv_2509_15074

open scoped ENNReal NNReal BigOperators Matrix

/-! ### Helper Lemmas on `natInfSum` over `MvPowerSeries V ℝ≥0∞` -/

theorem natInfSum_zero_mvPowerSeries {V : Type} :
    OmegaContinuousSemiring.natInfSum (fun _ : ℕ => (0 : MvPowerSeries V ℝ≥0∞)) = 0 := by
  ext σ
  rw [coeff_natInfSum_mvPowerSeries]
  simp

theorem natInfSum_mul_mvPowerSeries {V : Type} (F : ℕ → MvPowerSeries V ℝ≥0∞)
    (b : MvPowerSeries V ℝ≥0∞) :
    OmegaContinuousSemiring.natInfSum F * b =
      OmegaContinuousSemiring.natInfSum (fun n => F n * b) := by
  classical
  ext σ
  rw [MvPowerSeries.coeff_mul, coeff_natInfSum_mvPowerSeries]
  simp_rw [coeff_natInfSum_mvPowerSeries, MvPowerSeries.coeff_mul, ← ENNReal.tsum_mul_right]
  simpa only [infSum_ennreal] using
    OmegaContinuousSemiring.finset_sum_infSum (S := ℝ≥0∞) (Finset.antidiagonal σ)
      (fun p n => MvPowerSeries.coeff p.1 (F n) * MvPowerSeries.coeff p.2 b)

/-! ### Pointwise Order and Block-Matrix Kleene Star Identities over `MvPowerSeries V ℝ≥0∞` -/

section BlockMatStar

variable {V : Type}

/-- Coefficientwise partial order on `MvPowerSeries V ℝ≥0∞`. -/
@[expose] def SeriesLE (f g : MvPowerSeries V ℝ≥0∞) : Prop :=
  ∀ σ : V →₀ ℕ, MvPowerSeries.coeff σ f ≤ MvPowerSeries.coeff σ g

/-- Entrywise and coefficientwise partial order on matrices over `MvPowerSeries V ℝ≥0∞`. -/
@[expose] def MatSeriesLE {Q R : Type*} (A B : Matrix Q R (MvPowerSeries V ℝ≥0∞)) : Prop :=
  ∀ q r, SeriesLE (A q r) (B q r)

theorem SeriesLE.refl (f : MvPowerSeries V ℝ≥0∞) : SeriesLE f f := fun _ => le_rfl

theorem SeriesLE.trans {f g h : MvPowerSeries V ℝ≥0∞}
    (h1 : SeriesLE f g) (h2 : SeriesLE g h) : SeriesLE f h :=
  fun σ => (h1 σ).trans (h2 σ)

theorem SeriesLE.antisymm {f g : MvPowerSeries V ℝ≥0∞}
    (h1 : SeriesLE f g) (h2 : SeriesLE g f) : f = g :=
  MvPowerSeries.ext fun σ => le_antisymm (h1 σ) (h2 σ)

theorem SeriesLE.add {f₁ f₂ g₁ g₂ : MvPowerSeries V ℝ≥0∞}
    (h1 : SeriesLE f₁ g₁) (h2 : SeriesLE f₂ g₂) : SeriesLE (f₁ + f₂) (g₁ + g₂) := by
  intro σ
  simp only [map_add]
  exact add_le_add (h1 σ) (h2 σ)

theorem SeriesLE.mul {f₁ f₂ g₁ g₂ : MvPowerSeries V ℝ≥0∞}
    (h1 : SeriesLE f₁ g₁) (h2 : SeriesLE f₂ g₂) : SeriesLE (f₁ * f₂) (g₁ * g₂) := by
  classical
  intro σ
  simp only [MvPowerSeries.coeff_mul]
  exact Finset.sum_le_sum fun p _ => mul_le_mul' (h1 p.1) (h2 p.2)

theorem MatSeriesLE.refl {Q R : Type*} (A : Matrix Q R (MvPowerSeries V ℝ≥0∞)) :
    MatSeriesLE A A := fun _ _ => SeriesLE.refl _

theorem MatSeriesLE.of_eq {Q R : Type*} {A B : Matrix Q R (MvPowerSeries V ℝ≥0∞)} (h : A = B) :
    MatSeriesLE A B := h ▸ MatSeriesLE.refl A

theorem MatSeriesLE.trans {Q R : Type*} {A B C : Matrix Q R (MvPowerSeries V ℝ≥0∞)}
    (h1 : MatSeriesLE A B) (h2 : MatSeriesLE B C) : MatSeriesLE A C :=
  fun q r => (h1 q r).trans (h2 q r)

theorem MatSeriesLE.antisymm {Q R : Type*} {A B : Matrix Q R (MvPowerSeries V ℝ≥0∞)}
    (h1 : MatSeriesLE A B) (h2 : MatSeriesLE B A) : A = B :=
  Matrix.ext fun q r => (h1 q r).antisymm (h2 q r)

theorem MatSeriesLE.add {Q R : Type*} {A₁ A₂ B₁ B₂ : Matrix Q R (MvPowerSeries V ℝ≥0∞)}
    (h1 : MatSeriesLE A₁ B₁) (h2 : MatSeriesLE A₂ B₂) : MatSeriesLE (A₁ + A₂) (B₁ + B₂) :=
  fun q r => (h1 q r).add (h2 q r)

theorem MatSeriesLE.mul {Q R T : Type*} [Fintype R]
    {A₁ B₁ : Matrix Q R (MvPowerSeries V ℝ≥0∞)} {A₂ B₂ : Matrix R T (MvPowerSeries V ℝ≥0∞)}
    (h1 : MatSeriesLE A₁ B₁) (h2 : MatSeriesLE A₂ B₂) : MatSeriesLE (A₁ * A₂) (B₁ * B₂) := by
  intro q t σ
  simp only [Matrix.mul_apply, map_sum]
  exact Finset.sum_le_sum fun u _ => (h1 q u).mul (h2 u t) σ

/-- Least pre-fixed-point theorem for `matStar M * B` over `MvPowerSeries V ℝ≥0∞`:
if `B + M * X ≤ X`, then `matStar M * B ≤ X`. -/
theorem matStar_mul_le_of_le {Q R : Type*} [Fintype Q] [DecidableEq Q]
    {M : Matrix Q Q (MvPowerSeries V ℝ≥0∞)} {B X : Matrix Q R (MvPowerSeries V ℝ≥0∞)}
    (hX : MatSeriesLE (B + M * X) X) :
    MatSeriesLE (matStar M * B) X := by
  have hpart : ∀ N : ℕ, MatSeriesLE (∑ n ∈ Finset.range N, M ^ n * B) X := by
    intro N
    induction N with
    | zero =>
      intro q r σ
      simp
    | succ N ih =>
      have hsplit : (∑ n ∈ Finset.range (N + 1), M ^ n * B) =
          B + M * (∑ k ∈ Finset.range N, M ^ k * B) := by
        rw [Finset.sum_range_succ', pow_zero, Matrix.one_mul, add_comm]
        congr 1
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ', Matrix.mul_assoc]
      rw [hsplit]
      exact ((MatSeriesLE.refl B).add ((MatSeriesLE.refl M).mul ih)).trans hX
  intro q r σ
  have hexp : MvPowerSeries.coeff σ ((matStar M * B) q r) =
      ∑' n : ℕ, MvPowerSeries.coeff σ ((M ^ n * B) q r) := by
    simp only [Matrix.mul_apply, map_sum]
    have hterm : ∀ u : Q, MvPowerSeries.coeff σ (matStar M q u * B u r) =
        ∑' n : ℕ, MvPowerSeries.coeff σ ((M ^ n) q u * B u r) := fun u => by
      rw [matStar_apply, natInfSum_mul_mvPowerSeries, coeff_natInfSum_mvPowerSeries]
    simp_rw [hterm]
    simpa only [infSum_ennreal] using
      OmegaContinuousSemiring.finset_sum_infSum (S := ℝ≥0∞) Finset.univ
        (fun u n => MvPowerSeries.coeff σ ((M ^ n) q u * B u r))
  rw [hexp, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  have hN := hpart N q r σ
  simpa only [Matrix.sum_apply, map_sum] using hN

/-- Least pre-fixed-point theorem for `matStar M` over `MvPowerSeries V ℝ≥0∞`:
if `1 + M * X ≤ X`, then `matStar M ≤ X`. -/
theorem matStar_le_of_le {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M X : Matrix Q Q (MvPowerSeries V ℝ≥0∞)} (hX : MatSeriesLE (1 + M * X) X) :
    MatSeriesLE (matStar M) X := by
  simpa only [Matrix.mul_one] using matStar_mul_le_of_le (B := (1 : Matrix Q Q _)) hX

/-- Kleene star of a block-diagonal matrix over `MvPowerSeries V ℝ≥0∞`. -/
theorem matStar_blockDiag {Q₁ Q₂ : Type*} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂]
    (M₁ : Matrix Q₁ Q₁ (MvPowerSeries V ℝ≥0∞)) (M₂ : Matrix Q₂ Q₂ (MvPowerSeries V ℝ≥0∞)) :
    matStar (Matrix.fromBlocks M₁ 0 0 M₂) = Matrix.fromBlocks (matStar M₁) 0 0 (matStar M₂) := by
  have hpow : ∀ n : ℕ,
      (Matrix.fromBlocks M₁ 0 0 M₂) ^ n = Matrix.fromBlocks (M₁ ^ n) 0 0 (M₂ ^ n) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, pow_zero, Matrix.fromBlocks_one]
    | succ n ih =>
      rw [pow_succ, pow_succ, pow_succ, ih, Matrix.fromBlocks_multiply]
      simp
  refine Matrix.ext fun q r => ?_
  rw [matStar_apply]
  cases q <;> cases r <;>
    simp [hpow, matStar_apply, natInfSum_zero_mvPowerSeries]

/-- Block upper-triangular Kleene star identity (Kuich 1997, Theorem 4.6) over
`MvPowerSeries V ℝ≥0∞`. -/
theorem matStar_blockUpperTriangular {Q₁ Q₂ : Type*} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂]
    (M₁ : Matrix Q₁ Q₁ (MvPowerSeries V ℝ≥0∞))
    (B : Matrix Q₁ Q₂ (MvPowerSeries V ℝ≥0∞))
    (M₂ : Matrix Q₂ Q₂ (MvPowerSeries V ℝ≥0∞)) :
    matStar (Matrix.fromBlocks M₁ B 0 M₂) =
      Matrix.fromBlocks (matStar M₁) (matStar M₁ * B * matStar M₂) 0 (matStar M₂) := by
  let N := Matrix.fromBlocks M₁ B 0 M₂
  let X := Matrix.fromBlocks (matStar M₁) (matStar M₁ * B * matStar M₂) 0 (matStar M₂)
  have hfix : 1 + N * X = X := by
    simp only [N, X, ← Matrix.fromBlocks_one, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have h1 := (matStar_eq_one_add_mul M₁).symm
    have h2 := (matStar_eq_one_add_mul M₂).symm
    have h12 : M₁ * (matStar M₁ * B * matStar M₂) + B * matStar M₂ =
        matStar M₁ * B * matStar M₂ := by
      calc M₁ * (matStar M₁ * B * matStar M₂) + B * matStar M₂
          = (1 : Matrix Q₁ Q₁ _) * (B * matStar M₂) + (M₁ * matStar M₁) * (B * matStar M₂) := by
            rw [Matrix.one_mul, add_comm, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = (1 + M₁ * matStar M₁) * (B * matStar M₂) := (Matrix.add_mul _ _ _).symm
        _ = matStar M₁ * (B * matStar M₂) := by rw [h1]
        _ = matStar M₁ * B * matStar M₂ := (Matrix.mul_assoc _ _ _).symm
    rw [h1, h2, h12]
  have hle : MatSeriesLE (matStar N) X := matStar_le_of_le (MatSeriesLE.of_eq hfix)
  let Y := matStar N
  have hY : Y = 1 + N * Y := matStar_eq_one_add_mul N
  have hY_blocks : Y = Matrix.fromBlocks Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ Y.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks Y).symm
  have hY_eq :
      Matrix.fromBlocks Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ Y.toBlocks₂₂ =
      Matrix.fromBlocks (1 + M₁ * Y.toBlocks₁₁ + B * Y.toBlocks₂₁)
        (M₁ * Y.toBlocks₁₂ + B * Y.toBlocks₂₂)
        (M₂ * Y.toBlocks₂₁)
        (1 + M₂ * Y.toBlocks₂₂) := by
    calc Matrix.fromBlocks Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ Y.toBlocks₂₂
        = Y := hY_blocks.symm
      _ = 1 + N * Y := hY
      _ = Matrix.fromBlocks 1 0 0 1 +
          Matrix.fromBlocks M₁ B 0 M₂ *
            Matrix.fromBlocks Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ Y.toBlocks₂₂ := by
          rw [Matrix.fromBlocks_one, ← hY_blocks]
      _ = _ := by
          simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, Matrix.zero_mul, zero_add,
            add_assoc]
  have hY21_zero : Y.toBlocks₂₁ = 0 :=
    Matrix.ext fun q r => (hle (Sum.inr q) (Sum.inl r)).antisymm (fun _ => bot_le)
  have hY11_ge : MatSeriesLE (matStar M₁) Y.toBlocks₁₁ := by
    refine matStar_le_of_le ?_
    have h11 : Y.toBlocks₁₁ = 1 + M₁ * Y.toBlocks₁₁ := by
      have := congrArg Matrix.toBlocks₁₁ hY_eq
      simpa [hY21_zero] using this
    exact MatSeriesLE.of_eq h11.symm
  have hY22_ge : MatSeriesLE (matStar M₂) Y.toBlocks₂₂ := by
    refine matStar_le_of_le ?_
    have h22 : Y.toBlocks₂₂ = 1 + M₂ * Y.toBlocks₂₂ := by
      have := congrArg Matrix.toBlocks₂₂ hY_eq
      simpa using this
    exact MatSeriesLE.of_eq h22.symm
  have hY12_ge : MatSeriesLE (matStar M₁ * B * matStar M₂) Y.toBlocks₁₂ := by
    have h12 : Y.toBlocks₁₂ = B * Y.toBlocks₂₂ + M₁ * Y.toBlocks₁₂ := by
      have := congrArg Matrix.toBlocks₁₂ hY_eq
      simpa [add_comm] using this
    have hstep : MatSeriesLE (matStar M₁ * (B * Y.toBlocks₂₂)) Y.toBlocks₁₂ :=
      matStar_mul_le_of_le (MatSeriesLE.of_eq h12.symm)
    have hmono : MatSeriesLE (matStar M₁ * (B * matStar M₂)) (matStar M₁ * (B * Y.toBlocks₂₂)) :=
      (MatSeriesLE.refl _).mul ((MatSeriesLE.refl _).mul hY22_ge)
    simpa only [Matrix.mul_assoc] using hmono.trans hstep
  have hge : MatSeriesLE X Y := by
    intro q r
    cases q with
    | inl q =>
      cases r with
      | inl r => exact hY11_ge q r
      | inr r => exact hY12_ge q r
    | inr q =>
      cases r with
      | inl r => intro σ; simp [X]
      | inr r => exact hY22_ge q r
  exact hle.antisymm hge

/-- Schur-complement identity for the top-left block of a block matrix Kleene star over
`MvPowerSeries V ℝ≥0∞`:
`(fromBlocks D U V K)*₁₁ = (D + U * K* * V)*`. -/
theorem matStar_block_topLeft {Q₁ Q₂ : Type*} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂]
    (D : Matrix Q₁ Q₁ (MvPowerSeries V ℝ≥0∞))
    (U : Matrix Q₁ Q₂ (MvPowerSeries V ℝ≥0∞))
    (Vmat : Matrix Q₂ Q₁ (MvPowerSeries V ℝ≥0∞))
    (K : Matrix Q₂ Q₂ (MvPowerSeries V ℝ≥0∞)) :
    (matStar (Matrix.fromBlocks D U Vmat K)).toBlocks₁₁ = matStar (D + U * matStar K * Vmat) := by
  let N := Matrix.fromBlocks D U Vmat K
  let Ks := matStar K
  let E := D + U * Ks * Vmat
  let Es := matStar E
  let X := Matrix.fromBlocks Es (Es * U * Ks) (Ks * Vmat * Es) (Ks + Ks * Vmat * Es * U * Ks)
  have hKs : Ks = 1 + K * Ks := matStar_eq_one_add_mul K
  have hEs : Es = 1 + E * Es := matStar_eq_one_add_mul E
  have hfix : 1 + N * X = X := by
    simp only [N, X, ← Matrix.fromBlocks_one, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
      zero_add]
    have h11 : 1 + (D * Es + U * (Ks * Vmat * Es)) = Es := by
      calc 1 + (D * Es + U * (Ks * Vmat * Es))
          = 1 + (D + U * Ks * Vmat) * Es := by
            rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = Es := hEs.symm
    have h12 : D * (Es * U * Ks) + U * (Ks + Ks * Vmat * Es * U * Ks) = Es * U * Ks := by
      calc D * (Es * U * Ks) + U * (Ks + Ks * Vmat * Es * U * Ks)
          = D * (Es * (U * Ks)) + (U * Ks + U * (Ks * Vmat * Es * (U * Ks))) := by
            rw [Matrix.mul_add]
            simp only [Matrix.mul_assoc]
        _ = U * Ks + (D * Es * (U * Ks) + (U * Ks * Vmat) * Es * (U * Ks)) := by
            rw [add_left_comm]
            simp only [Matrix.mul_assoc]
        _ = (1 : Matrix Q₁ Q₁ _) * (U * Ks) + (E * Es) * (U * Ks) := by
            rw [Matrix.one_mul, ← Matrix.add_mul, ← Matrix.add_mul]
        _ = (1 + E * Es) * (U * Ks) := (Matrix.add_mul _ _ _).symm
        _ = Es * U * Ks := by rw [← hEs, Matrix.mul_assoc]
    have h21 : Vmat * Es + K * (Ks * Vmat * Es) = Ks * Vmat * Es := by
      calc Vmat * Es + K * (Ks * Vmat * Es)
          = (1 : Matrix Q₂ Q₂ _) * (Vmat * Es) + (K * Ks) * (Vmat * Es) := by
            rw [Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = (1 + K * Ks) * (Vmat * Es) := (Matrix.add_mul _ _ _).symm
        _ = Ks * Vmat * Es := by rw [← hKs, Matrix.mul_assoc]
    have h22 : 1 + (Vmat * (Es * U * Ks) + K * (Ks + Ks * Vmat * Es * U * Ks)) =
        Ks + Ks * Vmat * Es * U * Ks := by
      calc 1 + (Vmat * (Es * U * Ks) + K * (Ks + Ks * Vmat * Es * U * Ks))
          = (1 + K * Ks) + ((1 : Matrix Q₂ Q₂ _) * (Vmat * Es * U * Ks) +
              (K * Ks) * (Vmat * Es * U * Ks)) := by
            rw [Matrix.mul_add, Matrix.one_mul]
            simp only [Matrix.mul_assoc, add_assoc, add_left_comm]
        _ = (1 + K * Ks) + (1 + K * Ks) * (Vmat * Es * U * Ks) := by
            rw [← Matrix.add_mul]
        _ = Ks + Ks * Vmat * Es * U * Ks := by
            rw [← hKs]
            simp only [Matrix.mul_assoc]
    rw [h11, h12, h21, h22]
  have hle : MatSeriesLE (matStar N).toBlocks₁₁ Es := by
    have h := matStar_le_of_le (MatSeriesLE.of_eq hfix)
    intro q r
    exact h (Sum.inl q) (Sum.inl r)
  let Y := matStar N
  have hY : Y = 1 + N * Y := matStar_eq_one_add_mul N
  have hY_blocks : Y = Matrix.fromBlocks Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ Y.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks Y).symm
  have hY_eq :
      Matrix.fromBlocks Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ Y.toBlocks₂₂ =
      Matrix.fromBlocks (1 + (D * Y.toBlocks₁₁ + U * Y.toBlocks₂₁))
        (D * Y.toBlocks₁₂ + U * Y.toBlocks₂₂)
        (Vmat * Y.toBlocks₁₁ + K * Y.toBlocks₂₁)
        (1 + (Vmat * Y.toBlocks₁₂ + K * Y.toBlocks₂₂)) := by
    calc Matrix.fromBlocks Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ Y.toBlocks₂₂
        = Y := hY_blocks.symm
      _ = 1 + N * Y := hY
      _ = Matrix.fromBlocks 1 0 0 1 +
          Matrix.fromBlocks D U Vmat K *
            Matrix.fromBlocks Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₁ Y.toBlocks₂₂ := by
          rw [Matrix.fromBlocks_one, ← hY_blocks]
      _ = _ := by
          simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, zero_add]
  have h21 : Y.toBlocks₂₁ = Vmat * Y.toBlocks₁₁ + K * Y.toBlocks₂₁ := by
    simpa using congrArg Matrix.toBlocks₂₁ hY_eq
  have h11 : Y.toBlocks₁₁ = 1 + (D * Y.toBlocks₁₁ + U * Y.toBlocks₂₁) := by
    simpa using congrArg Matrix.toBlocks₁₁ hY_eq
  have h21_ge : MatSeriesLE (Ks * (Vmat * Y.toBlocks₁₁)) Y.toBlocks₂₁ :=
    matStar_mul_le_of_le (MatSeriesLE.of_eq h21.symm)
  have h11_ge : MatSeriesLE (1 + E * Y.toBlocks₁₁) Y.toBlocks₁₁ := by
    have hE_eq : 1 + E * Y.toBlocks₁₁ =
        1 + (D * Y.toBlocks₁₁ + U * (Ks * (Vmat * Y.toBlocks₁₁))) := by
      simp only [E, Matrix.add_mul, Matrix.mul_assoc]
    rw [hE_eq]
    have hmono : MatSeriesLE (1 + (D * Y.toBlocks₁₁ + U * (Ks * (Vmat * Y.toBlocks₁₁))))
        (1 + (D * Y.toBlocks₁₁ + U * Y.toBlocks₂₁)) :=
      (MatSeriesLE.refl _).add ((MatSeriesLE.refl _).add ((MatSeriesLE.refl _).mul h21_ge))
    exact hmono.trans (MatSeriesLE.of_eq h11.symm)
  exact hle.antisymm (matStar_le_of_le h11_ge)

/-- Reindexing a matrix along an equivalence `e : Q₁ ≃ Q₂` commutes with `matStar`. -/
theorem matStar_reindex {S : Type*} [OmegaContinuousSemiring S]
    {Q₁ Q₂ : Type*} [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (e : Q₁ ≃ Q₂) (M : Matrix Q₁ Q₁ S) (q r : Q₁) :
    matStar (M.submatrix e.symm e.symm) (e q) (e r) = matStar M q r := by
  have hpow : ∀ n : ℕ, ∀ u v : Q₁,
      ((M.submatrix e.symm e.symm) ^ n) (e u) (e v) = (M ^ n) u v := by
    intro n
    induction n with
    | zero =>
      intro u v
      by_cases h : u = v
      · subst h; simp
      · have hne : e u ≠ e v := fun heq => h (e.injective heq)
        simp [h, hne]
    | succ n ih =>
      intro u v
      simp only [pow_succ, Matrix.mul_apply]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [ih u w]
      simp [Matrix.submatrix_apply]
  simp only [matStar_apply]
  congr 1; funext n
  exact hpow n q r

end BlockMatStar

/-! ### Simultaneous Formal Power Series Substitution `substVar` -/

section SubstVar

variable {V : Type}

/-- Simultaneous substitution of variable `X` by power series `g` inside `f` over `ℝ≥0∞`:
`substVar X g f = ∑_{τ} f(τ) · (∏_{Y ≠ X} Y^{τ(Y)}) · g^{τ(X)}`. -/
noncomputable def substVar (X : V) (g f : MvPowerSeries V ℝ≥0∞) :
    MvPowerSeries V ℝ≥0∞ :=
  fun σ =>
    ∑' τ : V →₀ ℕ,
      MvPowerSeries.coeff τ f *
        MvPowerSeries.coeff σ (MvPowerSeries.monomial (τ.erase X) (1 : ℝ≥0∞) * g ^ (τ X))

theorem coeff_substVar (X : V) (g f : MvPowerSeries V ℝ≥0∞) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (substVar X g f) =
      ∑' τ : V →₀ ℕ,
        MvPowerSeries.coeff τ f *
          MvPowerSeries.coeff σ (MvPowerSeries.monomial (τ.erase X) (1 : ℝ≥0∞) * g ^ (τ X)) := by
  rfl

theorem substVar_zero (X : V) (g : MvPowerSeries V ℝ≥0∞) :
    substVar X g 0 = 0 := by
  ext σ; simp [coeff_substVar]

theorem substVar_one (X : V) (g : MvPowerSeries V ℝ≥0∞) :
    substVar X g 1 = 1 := by
  classical
  ext σ
  rw [coeff_substVar]
  have hterm : ∀ τ : V →₀ ℕ,
      MvPowerSeries.coeff τ (1 : MvPowerSeries V ℝ≥0∞) *
        MvPowerSeries.coeff σ (MvPowerSeries.monomial (τ.erase X) (1 : ℝ≥0∞) * g ^ (τ X)) =
      if τ = 0 then MvPowerSeries.coeff σ (1 : MvPowerSeries V ℝ≥0∞) else 0 := by
    intro τ
    rw [MvPowerSeries.coeff_one]
    by_cases h : τ = 0
    · subst h; simp
    · simp [h]
  simp_rw [hterm, tsum_ite_eq]

theorem substVar_add (X : V) (g f₁ f₂ : MvPowerSeries V ℝ≥0∞) :
    substVar X g (f₁ + f₂) = substVar X g f₁ + substVar X g f₂ := by
  ext σ
  simp only [coeff_substVar, map_add, add_mul]
  exact tsum_add

theorem substVar_finsetSum {α : Type*} (s : Finset α)
    (X : V) (g : MvPowerSeries V ℝ≥0∞) (F : α → MvPowerSeries V ℝ≥0∞) :
    substVar X g (∑ a ∈ s, F a) = ∑ a ∈ s, substVar X g (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [substVar_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, substVar_add, ih]

theorem substVar_natInfSum (X : V) (g : MvPowerSeries V ℝ≥0∞)
    (F : ℕ → MvPowerSeries V ℝ≥0∞) :
    substVar X g (OmegaContinuousSemiring.natInfSum F) =
      OmegaContinuousSemiring.natInfSum (fun n => substVar X g (F n)) := by
  ext σ
  rw [coeff_substVar, coeff_natInfSum_mvPowerSeries]
  simp_rw [coeff_natInfSum_mvPowerSeries, ← ENNReal.tsum_mul_right, coeff_substVar]
  exact OmegaContinuousSemiring.infSum_comm (S := ℝ≥0∞)
    (fun (τ : V →₀ ℕ) (n : ℕ) =>
      MvPowerSeries.coeff τ (F n) *
        MvPowerSeries.coeff σ (MvPowerSeries.monomial (τ.erase X) (1 : ℝ≥0∞) * g ^ (τ X)))

theorem substVar_mul (X : V) (g f₁ f₂ : MvPowerSeries V ℝ≥0∞) :
    substVar X g (f₁ * f₂) = substVar X g f₁ * substVar X g f₂ := by
  classical
  ext σ
  rw [coeff_substVar, MvPowerSeries.coeff_mul]
  let B : (V →₀ ℕ) → MvPowerSeries V ℝ≥0∞ :=
    fun τ => MvPowerSeries.monomial (τ.erase X) (1 : ℝ≥0∞) * g ^ (τ X)
  have hbasis : ∀ τ₁ τ₂ : V →₀ ℕ, B (τ₁ + τ₂) = B τ₁ * B τ₂ := by
    intro τ₁ τ₂
    dsimp only [B]
    have herase : (τ₁ + τ₂).erase X = τ₁.erase X + τ₂.erase X := by
      ext Y
      by_cases h : Y = X
      · subst h; simp
      · simp [Finsupp.erase_ne h]
    rw [herase, Finsupp.add_apply, pow_add]
    have hmon : MvPowerSeries.monomial (τ₁.erase X + τ₂.erase X) (1 : ℝ≥0∞) =
        MvPowerSeries.monomial (τ₁.erase X) 1 * MvPowerSeries.monomial (τ₂.erase X) 1 := by
      rw [MvPowerSeries.monomial_mul_monomial, mul_one]
    rw [hmon]
    ring
  have hlhs :
      (∑' τ : V →₀ ℕ, MvPowerSeries.coeff τ (f₁ * f₂) * MvPowerSeries.coeff σ (B τ)) =
      ∑' p : (V →₀ ℕ) × (V →₀ ℕ),
        MvPowerSeries.coeff p.1 f₁ * MvPowerSeries.coeff p.2 f₂ *
          MvPowerSeries.coeff σ (B p.1 * B p.2) := by
    rw [← tsum_fiberwise
      (fun p : (V →₀ ℕ) × (V →₀ ℕ) =>
        MvPowerSeries.coeff p.1 f₁ * MvPowerSeries.coeff p.2 f₂ *
          MvPowerSeries.coeff σ (B p.1 * B p.2))
      (fun p : (V →₀ ℕ) × (V →₀ ℕ) => p.1 + p.2)]
    congr 1; funext τ
    rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
    let e : ↥(Finset.antidiagonal τ) ≃
        ↥((fun p : (V →₀ ℕ) × (V →₀ ℕ) => p.1 + p.2) ⁻¹' {τ}) :=
      { toFun := fun ⟨p, hp⟩ => ⟨p, Finset.mem_antidiagonal.mp hp⟩
        invFun := fun ⟨p, hp⟩ => ⟨p, Finset.mem_antidiagonal.mpr hp⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.tsum_eq e, tsum_fintype,
      ← Finset.sum_coe_sort (Finset.antidiagonal τ)
        (fun p => MvPowerSeries.coeff p.1 f₁ * MvPowerSeries.coeff p.2 f₂ *
          MvPowerSeries.coeff σ (B τ))]
    refine Finset.sum_congr rfl fun ⟨p, hp⟩ _ => ?_
    have hsum : p.1 + p.2 = τ := Finset.mem_antidiagonal.mp hp
    change MvPowerSeries.coeff p.1 f₁ * MvPowerSeries.coeff p.2 f₂ *
        MvPowerSeries.coeff σ (B τ) =
      MvPowerSeries.coeff p.1 f₁ * MvPowerSeries.coeff p.2 f₂ *
        MvPowerSeries.coeff σ (B p.1 * B p.2)
    rw [← hsum, hbasis p.1 p.2]
  change (∑' τ : V →₀ ℕ, MvPowerSeries.coeff τ (f₁ * f₂) * MvPowerSeries.coeff σ (B τ)) = _
  rw [hlhs]
  have hexp : ∀ p : (V →₀ ℕ) × (V →₀ ℕ),
      MvPowerSeries.coeff p.1 f₁ * MvPowerSeries.coeff p.2 f₂ *
        MvPowerSeries.coeff σ (B p.1 * B p.2) =
      ∑ q ∈ Finset.antidiagonal σ,
        MvPowerSeries.coeff p.1 f₁ * MvPowerSeries.coeff p.2 f₂ *
          (MvPowerSeries.coeff q.1 (B p.1) * MvPowerSeries.coeff q.2 (B p.2)) := fun p => by
    rw [MvPowerSeries.coeff_mul, Finset.mul_sum]
  simp_rw [hexp]
  rw [show (∑' p : (V →₀ ℕ) × (V →₀ ℕ), ∑ q ∈ Finset.antidiagonal σ,
        MvPowerSeries.coeff p.1 f₁ * MvPowerSeries.coeff p.2 f₂ *
          (MvPowerSeries.coeff q.1 (B p.1) * MvPowerSeries.coeff q.2 (B p.2))) =
      ∑ q ∈ Finset.antidiagonal σ, ∑' p : (V →₀ ℕ) × (V →₀ ℕ),
        MvPowerSeries.coeff p.1 f₁ * MvPowerSeries.coeff p.2 f₂ *
          (MvPowerSeries.coeff q.1 (B p.1) * MvPowerSeries.coeff q.2 (B p.2)) from by
    simpa only [infSum_ennreal] using
      (OmegaContinuousSemiring.finset_sum_infSum (S := ℝ≥0∞) (Finset.antidiagonal σ)
        (fun q (p : (V →₀ ℕ) × (V →₀ ℕ)) =>
          MvPowerSeries.coeff p.1 f₁ * MvPowerSeries.coeff p.2 f₂ *
            (MvPowerSeries.coeff q.1 (B p.1) * MvPowerSeries.coeff q.2 (B p.2)))).symm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_substVar, coeff_substVar]
  rw [show
      (∑' τ : V →₀ ℕ, MvPowerSeries.coeff τ f₁ * MvPowerSeries.coeff q.1 (B τ)) *
        (∑' τ : V →₀ ℕ, MvPowerSeries.coeff τ f₂ * MvPowerSeries.coeff q.2 (B τ)) =
      ∑' p : (V →₀ ℕ) × (V →₀ ℕ),
        (MvPowerSeries.coeff p.1 f₁ * MvPowerSeries.coeff q.1 (B p.1)) *
          (MvPowerSeries.coeff p.2 f₂ * MvPowerSeries.coeff q.2 (B p.2)) from by
    simpa only [infSum_ennreal] using
      OmegaContinuousSemiring.infSum_mul_infSum (S := ℝ≥0∞)
        (fun τ => MvPowerSeries.coeff τ f₁ * MvPowerSeries.coeff q.1 (B τ))
        (fun τ => MvPowerSeries.coeff τ f₂ * MvPowerSeries.coeff q.2 (B τ))]
  congr 1; funext p
  ring

theorem substVar_toSeries [DecidableEq V] (X : V) (g : MvPowerSeries V ℝ≥0∞) (e : LinEntry V) :
    substVar X g e.toSeries =
      if e.var = some X then MvPowerSeries.C (e.weight : ℝ≥0∞) * g else e.toSeries := by
  ext σ
  rw [coeff_substVar]
  cases hv : e.var with
  | none =>
    simp only [reduceCtorEq, ite_false]
    have hterm : ∀ τ : V →₀ ℕ,
        MvPowerSeries.coeff τ e.toSeries *
          MvPowerSeries.coeff σ (MvPowerSeries.monomial (τ.erase X) 1 * g ^ (τ X)) =
        if τ = 0 then MvPowerSeries.coeff σ e.toSeries else 0 := by
      intro τ
      rw [LinEntry.coeff_toSeries, hv]
      by_cases h0 : τ = 0
      · subst h0
        simp only [ite_true, Finsupp.erase_zero, Finsupp.coe_zero, Pi.zero_apply, pow_zero,
          mul_one, MvPowerSeries.monomial_zero_eq_C, map_one, MvPowerSeries.coeff_one,
          LinEntry.coeff_toSeries, hv]
        by_cases hσ : σ = 0 <;> simp [hσ]
      · simp [h0]
    simp_rw [hterm, tsum_ite_eq]
  | some Y =>
    have hterm : ∀ τ : V →₀ ℕ,
        MvPowerSeries.coeff τ e.toSeries *
          MvPowerSeries.coeff σ (MvPowerSeries.monomial (τ.erase X) 1 * g ^ (τ X)) =
        if τ = Finsupp.single Y 1 then
          (e.weight : ℝ≥0∞) *
            MvPowerSeries.coeff σ
              (MvPowerSeries.monomial ((Finsupp.single Y 1).erase X) 1 * g ^ (Finsupp.single Y 1 X))
        else 0 := by
      intro τ
      rw [LinEntry.coeff_toSeries, hv]
      by_cases h1 : τ = Finsupp.single Y 1
      · subst h1; simp
      · simp [h1]
    simp_rw [hterm, tsum_ite_eq]
    by_cases hYX : Y = X
    · subst hYX
      simp [MvPowerSeries.coeff_C_mul]
    · simp only [Option.some.injEq, hYX, ite_false]
      have hsingle0 : Finsupp.single Y (1 : ℕ) X = 0 := Finsupp.single_eq_of_ne (Ne.symm hYX)
      have her : (Finsupp.single Y (1 : ℕ)).erase X = Finsupp.single Y 1 := by
        ext Z
        by_cases hZ : Z = X
        · subst hZ; simp [hsingle0]
        · simp [Finsupp.erase_ne hZ]
      rw [her, hsingle0, pow_zero, mul_one,
        MvPowerSeries.coeff_monomial, LinEntry.coeff_toSeries, hv]
      by_cases hσ : σ = Finsupp.single Y 1
      · subst hσ; simp
      · simp [hσ]

theorem substVar_matrix_pow {Q : Type*} [Fintype Q] [DecidableEq Q]
    (X : V) (g : MvPowerSeries V ℝ≥0∞) (M : Matrix Q Q (MvPowerSeries V ℝ≥0∞))
    (n : ℕ) (q r : Q) :
    ((M.map (substVar X g)) ^ n) q r = substVar X g ((M ^ n) q r) := by
  induction n generalizing q r with
  | zero =>
    by_cases h : q = r
    · subst h; simp [substVar_one]
    · simp [h, substVar_zero]
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply, Matrix.map_apply]
    rw [substVar_finsetSum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [substVar_mul, ih]

theorem substVar_matStar {Q : Type*} [Fintype Q] [DecidableEq Q]
    (X : V) (g : MvPowerSeries V ℝ≥0∞) (M : Matrix Q Q (MvPowerSeries V ℝ≥0∞))
    (q r : Q) :
    matStar (M.map (substVar X g)) q r = substVar X g (matStar M q r) := by
  rw [matStar_apply, matStar_apply, substVar_natInfSum]
  congr 1; funext n
  exact substVar_matrix_pow X g M n q r

theorem seriesMass_substVar_of_mass_one (X : V)
    {g : MvPowerSeries V ℝ≥0∞} (hg : FinLinAut.seriesMass g = 1) (f : MvPowerSeries V ℝ≥0∞) :
    FinLinAut.seriesMass (substVar X g f) = FinLinAut.seriesMass f := by
  classical
  rw [FinLinAut.seriesMass_eq_tsum, FinLinAut.seriesMass_eq_tsum]
  simp_rw [coeff_substVar]
  rw [tsum_comm]
  congr 1; funext τ
  rw [ENNReal.tsum_mul_left]
  change MvPowerSeries.coeff τ f *
      FinLinAut.seriesMass (MvPowerSeries.monomial (τ.erase X) (1 : ℝ≥0∞) * g ^ (τ X)) =
    MvPowerSeries.coeff τ f
  rw [FinLinAut.seriesMass_mul]
  have hmon : FinLinAut.seriesMass (MvPowerSeries.monomial (τ.erase X) (1 : ℝ≥0∞)) = 1 := by
    rw [FinLinAut.seriesMass_eq_tsum]
    simp_rw [MvPowerSeries.coeff_monomial]
    exact tsum_ite_eq (τ.erase X) 1
  have hpow : ∀ k : ℕ, FinLinAut.seriesMass (g ^ k) = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, FinLinAut.seriesMass_mul, ih, hg, mul_one]
  rw [hmon, hpow, mul_one, mul_one]

/-- Specialization of `substVar X 1`: marginalizing `X` sets `X := 0` (`§4.1`). -/
theorem coeff_substVar_one (X : V) (f : MvPowerSeries V ℝ≥0∞) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (substVar X 1 f) =
      if σ X = 0 then ∑' k : ℕ, MvPowerSeries.coeff (σ + Finsupp.single X k) f else 0 := by
  classical
  rw [coeff_substVar]
  simp_rw [one_pow, mul_one, MvPowerSeries.coeff_monomial]
  by_cases hσ : σ X = 0
  · simp only [hσ, ite_true]
    have hsplit : ∀ τ : V →₀ ℕ,
        MvPowerSeries.coeff τ f * (if σ = τ.erase X then 1 else 0) =
        if τ = σ + Finsupp.single X (τ X) then MvPowerSeries.coeff τ f else 0 := by
      intro τ
      have hiff : σ = τ.erase X ↔ τ = σ + Finsupp.single X (τ X) := by
        constructor
        · intro h
          ext Y
          by_cases hY : Y = X
          · subst hY; simp [hσ]
          · have h1 := DFunLike.congr_fun h Y
            rw [Finsupp.erase_ne hY] at h1
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hY, add_zero]
            exact h1.symm
        · intro h
          ext Y
          by_cases hY : Y = X
          · subst hY; simp [hσ]
          · have h1 := DFunLike.congr_fun h Y
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hY, add_zero] at h1
            rw [Finsupp.erase_ne hY]
            exact h1.symm
      split_ifs with h1 h2 h2
      · exact mul_one _
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · exact mul_zero _
    simp_rw [hsplit]
    let e : ℕ ≃ ↥{τ : V →₀ ℕ | τ = σ + Finsupp.single X (τ X)} :=
      { toFun := fun k => ⟨σ + Finsupp.single X k, by simp [hσ]⟩
        invFun := fun τ => τ.1 X
        left_inv := fun k => by simp [hσ]
        right_inv := fun ⟨τ, hτ⟩ => Subtype.ext hτ.symm }
    rw [← tsum_subtype_eq_of_support_subset (s := {τ : V →₀ ℕ | τ = σ + Finsupp.single X (τ X)})]
    · rw [← Equiv.tsum_eq e]
      congr 1; funext k
      have hk : σ + Finsupp.single X k = σ + Finsupp.single X ((σ + Finsupp.single X k) X) := by
        simp [hσ]
      change (if σ + Finsupp.single X k = σ + Finsupp.single X ((σ + Finsupp.single X k) X) then
          MvPowerSeries.coeff (σ + Finsupp.single X k) f else 0) = _
      split_ifs
      rfl
    · intro τ hτ
      simp only [Function.mem_support, ne_eq] at hτ
      by_contra hnot
      have hne : τ ≠ σ + Finsupp.single X (τ X) := hnot
      exact hτ (by simp only [hne, ite_false])
  · simp only [hσ, ite_false]
    refine tsum_eq_zero_iff.mpr fun τ => ?_
    have hne : σ ≠ τ.erase X := by
      intro h
      have h1 := DFunLike.congr_fun h X
      simp only [Finsupp.erase_same] at h1
      exact hσ h1
    simp only [hne, ite_false, mul_zero]

/-- Specialization of `substVar X 0`: restricts `f` to valuations with `σ X = 0` (`§4.5`). -/
theorem coeff_substVar_zero (X : V) (f : MvPowerSeries V ℝ≥0∞) (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (substVar X 0 f) = if σ X = 0 then MvPowerSeries.coeff σ f else 0 := by
  classical
  rw [coeff_substVar]
  have hterm : ∀ τ : V →₀ ℕ,
      MvPowerSeries.coeff τ f *
        MvPowerSeries.coeff σ (MvPowerSeries.monomial (τ.erase X) (1 : ℝ≥0∞) * (0 : _) ^ (τ X)) =
      if τ = σ ∧ σ X = 0 then MvPowerSeries.coeff σ f else 0 := by
    intro τ
    by_cases hτX : τ X = 0
    · rw [hτX, pow_zero, mul_one, MvPowerSeries.coeff_monomial]
      have her : τ.erase X = τ := by
        ext Y
        by_cases hY : Y = X
        · subst hY; simp [hτX]
        · simp [Finsupp.erase_ne hY]
      rw [her]
      by_cases hτσ : τ = σ
      · subst hτσ; simp [hτX]
      · have hne : σ ≠ τ := Ne.symm hτσ
        simp [hτσ, hne]
    · rw [zero_pow hτX, mul_zero, map_zero, mul_zero]
      by_cases h : τ = σ ∧ σ X = 0
      · exfalso; exact hτX (h.1 ▸ h.2)
      · simp [h]
  simp_rw [hterm]
  by_cases hσ : σ X = 0
  · simp only [hσ, and_true, ite_true, tsum_ite_eq]
  · simp only [hσ, and_false, ite_false, tsum_zero]

/-- Specialization of `substVar Y (X Y * X X)` (both `X = Y` and `X ≠ Y`):
implements `X += Y` (`§4.3`). -/
theorem coeff_substVar_incrVar [DecidableEq V] (X Y : V) (f : MvPowerSeries V ℝ≥0∞)
    (σ : V →₀ ℕ) :
    MvPowerSeries.coeff σ (substVar Y (MvPowerSeries.X Y * MvPowerSeries.X X) f) =
      ∑' τ : V →₀ ℕ, if τ + Finsupp.single X (τ Y) = σ then MvPowerSeries.coeff τ f else 0 := by
  rw [coeff_substVar]
  congr 1; funext τ
  have hXpow : ∀ (Z : V) (k : ℕ),
      (MvPowerSeries.X Z : MvPowerSeries V ℝ≥0∞) ^ k =
        MvPowerSeries.monomial (Finsupp.single Z k) (1 : ℝ≥0∞) := fun Z k => by
    ext μ
    rw [MvPowerSeries.coeff_X_pow, MvPowerSeries.coeff_monomial]
  have hpow : (MvPowerSeries.X Y * MvPowerSeries.X X : MvPowerSeries V ℝ≥0∞) ^ (τ Y) =
      MvPowerSeries.monomial (Finsupp.single Y (τ Y) + Finsupp.single X (τ Y)) (1 : ℝ≥0∞) := by
    rw [mul_pow, hXpow Y (τ Y), hXpow X (τ Y), MvPowerSeries.monomial_mul_monomial, mul_one]
  rw [hpow, MvPowerSeries.monomial_mul_monomial, mul_one]
  have hadd : τ.erase Y + (Finsupp.single Y (τ Y) + Finsupp.single X (τ Y)) =
      τ + Finsupp.single X (τ Y) := by
    rw [← add_assoc]
    congr 1
    ext Z
    by_cases hZ : Z = Y
    · subst hZ; simp
    · simp [Finsupp.erase_ne hZ, Finsupp.single_eq_of_ne hZ]
  rw [hadd, MvPowerSeries.coeff_monomial]
  by_cases h : τ + Finsupp.single X (τ Y) = σ
  · simp [h]
  · have h' : σ ≠ τ + Finsupp.single X (τ Y) := Ne.symm h
    simp [h, h']

end SubstVar

/-! ### Bernoulli Distribution PGA (`fig:basicDistrAutomata`) & Example 1 Mass (`ex:fps`) -/

/-- Bernoulli distribution PGA `𝒜_{Bern_X(p)}` (`fig:basicDistrAutomata`): 2 states, initial `0`
with weight `1`, final weights `1 - p` and `1`, transition `0 --pX--> 1`. -/
@[expose] def bernPGA {V : Type} (p : ℝ≥0) (X : V) : FinLinAut V where
  numStates := 2
  numStates_pos := by decide
  trans q r := if q.1 = 0 ∧ r.1 = 1 then LinEntry.ofVar p X else LinEntry.zero
  init q := if q.1 = 0 then LinEntry.eps 1 else LinEntry.zero
  final q := if q.1 = 0 then LinEntry.eps (1 - p) else LinEntry.eps 1

theorem bernPGA_isNormalized {V : Type} (p : ℝ≥0) (X : V) : (bernPGA p X).IsNormalized := by
  constructor
  · intro q
    by_cases h : q.1 = 0
    · simpa [bernPGA, h] using (LinEntry.isNormalized_eps (V := V) 1)
    · simpa [bernPGA, h] using (LinEntry.isNormalized_zero (V := V))
  · intro q
    by_cases h : q.1 = 0
    · simpa [bernPGA, h] using (LinEntry.isNormalized_eps (V := V) (1 - p))
    · simpa [bernPGA, h] using (LinEntry.isNormalized_eps (V := V) 1)

/-- Exact behavior of `bernPGA p X`: `‖𝒜_{Bern_X(p)}‖ = (1 - p) + p · X` (`main.tex:637`). -/
theorem bernPGA_behavior {V : Type} (p : ℝ≥0) (X : V) :
    (bernPGA p X).behavior =
      MvPowerSeries.C ((1 - p : ℝ≥0) : ℝ≥0∞) +
        MvPowerSeries.C (p : ℝ≥0∞) * MvPowerSeries.X X := by
  let M : Matrix (Fin 2) (Fin 2) (MvPowerSeries V ℝ≥0∞) :=
    (bernPGA p X).toWeightedAutomaton.trans
  have h2 : M ^ 2 = 0 := by
    ext q r
    rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases q <;> fin_cases r <;> simp [M, bernPGA]
  have hpow : ∀ n : ℕ, n ≥ 2 → M ^ n = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [pow_add, h2, mul_zero]
  rw [FinLinAut.behavior_eq_toWeightedAutomaton, WeightedAutomaton.behavior_eq_natInfSum]
  ext σ
  rw [coeff_natInfSum_mvPowerSeries]
  let term : ℕ → ℝ≥0∞ := fun n => MvPowerSeries.coeff σ
    (∑ q : Fin 2, ∑ r : Fin 2,
      (bernPGA p X).toWeightedAutomaton.init q * (M ^ n) q r *
      (bernPGA p X).toWeightedAutomaton.final r)
  change (∑' n : ℕ, term n) = _
  have hzero : ∀ n : ℕ, n ≥ 2 → term n = 0 := by
    intro n hn
    simp only [term, hpow n hn, Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
      map_zero]
  have hzero' : ∀ n ∉ Finset.range 2, term n = 0 := by
    intro n hn
    exact hzero n (by simp only [Finset.mem_range, not_lt] at hn; omega)
  rw [tsum_eq_sum hzero', Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : term 0 = MvPowerSeries.coeff σ (MvPowerSeries.C ((1 - p : ℝ≥0) : ℝ≥0∞)) := by
    simp only [term, pow_zero, Fin.sum_univ_two, Matrix.one_apply,
      FinLinAut.toWeightedAutomaton_init, FinLinAut.toWeightedAutomaton_final, bernPGA]
    simp
  have h1 : term 1 = MvPowerSeries.coeff σ (MvPowerSeries.C (p : ℝ≥0∞) * MvPowerSeries.X X) := by
    simp only [term, pow_one, Fin.sum_univ_two, FinLinAut.toWeightedAutomaton_init,
      FinLinAut.toWeightedAutomaton_final, M, FinLinAut.toWeightedAutomaton_trans, bernPGA]
    simp
  rw [h0, h1, map_add]

theorem bernPGA_mass {V : Type} {p : ℝ≥0} (hp1 : p ≤ 1) (X : V) :
    (bernPGA p X).mass = 1 := by
  rw [FinLinAut.mass_eq_seriesMass, bernPGA_behavior, FinLinAut.seriesMass_add,
    ← LinEntry.toSeries_eps (V := V) (1 - p), FinLinAut.seriesMass_toSeries,
    ← LinEntry.toSeries_ofVar p X, FinLinAut.seriesMass_toSeries]
  simp only [LinEntry.eps_weight, LinEntry.ofVar_weight, ← ENNReal.coe_add,
    tsub_add_cancel_of_le hp1, ENNReal.coe_one]

/-- Bernoulli distribution `DistPGA` for `p ≤ 1`. -/
def DistPGA.bern (p : ℝ≥0) (hp1 : p ≤ 1) : DistPGA where
  aut := bernPGA p ()
  normalized := bernPGA_isNormalized p ()
  mass_eq_one := bernPGA_mass hp1 ()

/-- Concrete joint distribution from Example 1 (`ex:fps`, `main.tex:569`):
`½ Y + ¼ X Y² + ⅛ X² Y³ + …` over variables `X = 0, Y = 1` in `Fin 2`. -/
noncomputable def exampleFPS : MvPowerSeries (Fin 2) ℝ≥0∞ :=
  OmegaContinuousSemiring.natInfSum fun n : ℕ =>
    MvPowerSeries.C ((2⁻¹ : ℝ≥0∞) ^ (n + 1)) * MvPowerSeries.X 0 ^ n * MvPowerSeries.X 1 ^ (n + 1)

/-- Example 1 (`ex:fps`, `main.tex:569`): `exampleFPS` is a proper PGF (mass `1`). -/
theorem exampleFPS_mass : FinLinAut.seriesMass exampleFPS = 1 := by
  unfold exampleFPS
  rw [FinLinAut.seriesMass_natInfSum]
  have hterm : ∀ n : ℕ,
      FinLinAut.seriesMass
        (MvPowerSeries.C ((2⁻¹ : ℝ≥0∞) ^ (n + 1)) * MvPowerSeries.X (0 : Fin 2) ^ n *
          MvPowerSeries.X (1 : Fin 2) ^ (n + 1)) = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
    intro n
    rw [mul_assoc, FinLinAut.seriesMass_C_mul, FinLinAut.seriesMass_mul]
    have hX : ∀ (v : Fin 2) (k : ℕ),
        FinLinAut.seriesMass (MvPowerSeries.X v ^ k : MvPowerSeries (Fin 2) ℝ≥0∞) = 1 := by
      intro v k
      rw [FinLinAut.seriesMass_eq_tsum]
      simp_rw [MvPowerSeries.coeff_X_pow]
      exact tsum_ite_eq (Finsupp.single v k) 1
    rw [hX 0 n, hX 1 (n + 1), mul_one, mul_one]
  simp_rw [hterm, ENNReal.tsum_geometric_add_one]
  have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
    rw [← ENNReal.coe_one,
      show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by
        rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat],
      ← ENNReal.coe_sub]
    congr 1; ext
    rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
    push_cast; norm_num
  rw [hsub, ENNReal.mul_inv_cancel (by simp) (by simp)]

end Papers.arxiv_2509_15074
