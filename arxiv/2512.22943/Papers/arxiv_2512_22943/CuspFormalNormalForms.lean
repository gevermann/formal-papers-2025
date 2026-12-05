module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Remizov, "A Note on the Legendre
   Transformation", arXiv:2512.22943 (v3), https://arxiv.org/abs/2512.22943v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2512_22943.Curves

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Hensel
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Formal Power-Series Normal Forms for Cusps of Order Two and Three

Formalization of the formal normal-form aspect of Section 1, Example 1 of Alexey Remizov,
*A Note on the Legendre Transformation* (`arXiv:2512.22943v3`, `Legendre.tex`, lines 112–114),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_22943.cuspOrderTwo_formalNormalForm`: any formal cusp `(X^2 u, X^3 v)`
  with nonzero leading coefficients is formally equivalent to `(τ^2, τ^3)`.
- `Papers.arxiv_2512_22943.cuspOrderThree_formalNormalForm`: any formal cusp `(X^3 u, X^4 v)`
  with nonzero leading coefficients is formally equivalent to `(τ^3, τ^4)`.

## Source correspondence

- `arXiv:2512.22943v3` (`Legendre.tex`, Section 1, Example 1, lines 112–114): formal
  power-series normal forms for cusps of order `(n, n + 1)` with `n = 2, 3`.

## Formalization Notes

None in Section 1.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_22943

private lemma coeff_single_one_mul_of_constantCoeff_zero {σ R : Type*} [CommRing R]
    {f g : MvPowerSeries σ R} (hf : MvPowerSeries.constantCoeff f = 0) (i : σ) :
    MvPowerSeries.coeff (Finsupp.single i 1) (f * g) =
      MvPowerSeries.coeff (Finsupp.single i 1) f * MvPowerSeries.constantCoeff g := by
  classical
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (Finsupp.single i 1, 0)]
  · rw [MvPowerSeries.coeff_zero_eq_constantCoeff]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    have hsum : ∀ j, a j + b j = if j = i then 1 else 0 := fun j ↦ by
      simpa [Finsupp.single_apply, eq_comm] using congrArg (· j) hab
    have ha0_or_b0 : a = 0 ∨ b = 0 := by
      have ha_le : a i ≤ 1 := by have := hsum i; simp at this; omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha_le with ha0 | ha1
      · left; ext j; by_cases hj : j = i <;>
          have := hsum j <;> simp [hj, Finsupp.coe_zero] at this ⊢ <;> omega
      · right; ext j; by_cases hj : j = i <;>
          have := hsum j <;> simp [hj, Finsupp.coe_zero] at this ⊢ <;> omega
    rcases ha0_or_b0 with rfl | rfl
    · rw [MvPowerSeries.coeff_zero_eq_constantCoeff, hf, zero_mul]
    · rw [add_zero] at hab; subst hab; exact absurd rfl hne
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero _)) h

private lemma coeff_single_one_pow_ge_two {σ R : Type*} [CommRing R]
    {f : MvPowerSeries σ R} (hf : MvPowerSeries.constantCoeff f = 0) {k : ℕ} (hk : 2 ≤ k)
    (i : σ) : MvPowerSeries.coeff (Finsupp.single i 1) (f ^ k) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [pow_succ', coeff_single_one_mul_of_constantCoeff_zero hf, map_pow, hf,
    zero_pow (Nat.succ_ne_zero m), mul_zero]

private lemma constantCoeff_powerSeries_subst_mv {σ R : Type*} [CommRing R]
    {a : MvPowerSeries σ R} (ha : MvPowerSeries.constantCoeff a = 0) (f : PowerSeries R) :
    MvPowerSeries.constantCoeff (f.subst a) = PowerSeries.constantCoeff f := by
  simpa using PowerSeries.constantCoeff_subst_of_constantCoeff_zero ha f

private lemma coeff_one_pow_of_constantCoeff_one (f : PowerSeries ℝ)
    (hf : PowerSeries.constantCoeff f = 1) (k : ℕ) :
    PowerSeries.coeff 1 (f ^ k) = (k : ℝ) * PowerSeries.coeff 1 f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    dsimp only
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hf, one_pow, ih]
    push_cast; ring

private lemma exists_odd_pow_eq_real {n : ℕ} (hn : Odd n) (a : ℝ) (ha : a ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ c ^ n = a := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn.pos
  by_cases ha0 : 0 ≤ a
  · refine ⟨a ^ (1 / (n : ℝ)), (Real.rpow_pos_of_pos (lt_of_le_of_ne ha0 ha.symm) _).ne', ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha0, one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  · have ha_neg : 0 < -a := neg_pos.mpr (lt_of_not_ge ha0)
    refine ⟨-((-a) ^ (1 / (n : ℝ))), neg_ne_zero.mpr (Real.rpow_pos_of_pos ha_neg _).ne', ?_⟩
    rw [hn.neg_pow, ← Real.rpow_natCast, ← Real.rpow_mul ha_neg.le,
      one_div_mul_cancel hn_pos.ne', Real.rpow_one, neg_neg]

private lemma subst_subst_assoc (f g h : PowerSeries ℝ)
    (hg : PowerSeries.constantCoeff g = 0) (hh : PowerSeries.constantCoeff h = 0) :
    f.subst (g.subst h) = PowerSeries.subst h (f.subst g) :=
  (PowerSeries.subst_comp_subst_apply (.of_constantCoeff_zero' hg)
    (.of_constantCoeff_zero' hh) f).symm

private lemma exists_param_pow_eq_and_inv {φ ψ u v : PowerSeries ℝ} {n : ℕ}
    (hn : (n : ℝ) ≠ 0) (hφ : φ = PowerSeries.X ^ n * u)
    (hψ : ψ = PowerSeries.X ^ (n + 1) * v) (hv : PowerSeries.constantCoeff v ≠ 0)
    {ε c : ℝ} (hc : c ≠ 0) (hcu : PowerSeries.constantCoeff (PowerSeries.C ε * u) = c ^ n) :
    ∃ S R : PowerSeries ℝ,
      PowerSeries.constantCoeff S = 0 ∧ PowerSeries.coeff 1 S = c ∧
      S ^ n = PowerSeries.C ε * φ ∧ PowerSeries.constantCoeff R = 0 ∧
      PowerSeries.coeff 1 R = c⁻¹ ∧ R.subst S = PowerSeries.X ∧
      PowerSeries.X ^ (n + 1) ∣ ψ.subst R ∧
      PowerSeries.coeff (n + 1) (ψ.subst R) ≠ 0 := by
  obtain ⟨w, hw_pow, hw_c⟩ := PowerSeries.exists_pow_eq_of_constantCoeff_eq_pow hn hc hcu
  let S : PowerSeries ℝ := PowerSeries.X * w
  have hS0 : PowerSeries.constantCoeff S = 0 := by simp [S]
  have hS1 : PowerSeries.coeff 1 S = c := by simp [S, hw_c]
  have hS_unit : IsUnit (PowerSeries.coeff 1 S) := hS1 ▸ hc.isUnit
  let R := S.substInvOfIsUnit hS_unit
  have hR0 : PowerSeries.constantCoeff R = 0 := S.constantCoeff_substInvOfIsUnit hS_unit
  have hR1 : PowerSeries.coeff 1 R = c⁻¹ := by
    rw [PowerSeries.coeff_one_substInvOfIsUnit]; simp [hS1]
  refine ⟨S, R, hS0, hS1,
    by rw [hφ, show S ^ n = PowerSeries.X ^ n * w ^ n by simp [S]; ring, hw_pow]; ring,
    hR0, hR1, S.subst_substInvOfIsUnit_left hS0 hS_unit,
    PowerSeries.X_pow_dvd_subst hR0 (hψ ▸ dvd_mul_right _ _), ?_⟩
  have hord : ((n + 1 : ℕ) : ℕ∞) ≤ ψ.order := by
    rw [hψ]; exact le_trans (by simp) (PowerSeries.le_order_mul _ _)
  rw [PowerSeries.coeff_subst_eq_mul_pow hR0 hord, Algebra.algebraMap_self, RingHom.id_apply,
    hR1, hψ, show PowerSeries.coeff (n + 1) (PowerSeries.X ^ (n + 1) * v) =
      PowerSeries.constantCoeff v by simp [PowerSeries.coeff_X_pow_mul']]
  exact mul_ne_zero hv (pow_ne_zero (n + 1) (inv_ne_zero hc))

private lemma powerSeries_even_odd_decomp (f : PowerSeries ℝ) :
    f = (PowerSeries.mk fun k ↦ PowerSeries.coeff (2 * k) f).subst (PowerSeries.X ^ 2) +
      PowerSeries.X *
        (PowerSeries.mk fun k ↦ PowerSeries.coeff (2 * k + 1) f).subst (PowerSeries.X ^ 2) := by
  ext m
  rw [map_add, PowerSeries.coeff_subst_X_pow (by decide : (2 : ℕ) ≠ 0),
    Algebra.algebraMap_self, RingHom.id_apply]
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have h2 : PowerSeries.coeff (2 * k) ((PowerSeries.X : PowerSeries ℝ) *
        (PowerSeries.mk fun j ↦ PowerSeries.coeff (2 * j + 1) f).subst
          (PowerSeries.X ^ 2 : PowerSeries ℝ)) = 0 := by
      cases k with
      | zero => simp
      | succ k =>
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_subst_X_pow (by decide : (2 : ℕ) ≠ 0)]
        simp [show ¬ 2 ∣ 2 * k + 1 by omega]
    rw [h2, add_zero, ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_right 2 k) h]
    simp [Nat.mul_div_cancel_left k (by decide : 0 < 2)]
  · have h1 : ¬ 2 ∣ 2 * k + 1 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, zero_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_subst_X_pow (by decide : (2 : ℕ) ≠ 0),
      ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_right 2 k) h]
    simp [Nat.mul_div_cancel_left k (by decide : 0 < 2)]

/-- Formal normal form for a cusp of order two: any pair `(φ, ψ) = (X^2 u, X^3 v)` with nonzero
constant terms of `u, v` is formally equivalent to `(τ^2, τ^3)`. -/
theorem cuspOrderTwo_formalNormalForm {φ ψ u v : PowerSeries ℝ}
    (hφ : φ = PowerSeries.X ^ 2 * u) (hψ : ψ = PowerSeries.X ^ 3 * v)
    (hu : PowerSeries.constantCoeff u ≠ 0) (hv : PowerSeries.constantCoeff v ≠ 0) :
    ∃ (F G : MvPowerSeries (Fin 2) ℝ) (τ : PowerSeries ℝ),
      MvPowerSeries.constantCoeff F = 0 ∧ MvPowerSeries.constantCoeff G = 0 ∧
      Matrix.det ![![MvPowerSeries.coeff (Finsupp.single 0 1) F,
          MvPowerSeries.coeff (Finsupp.single 1 1) F],
        ![MvPowerSeries.coeff (Finsupp.single 0 1) G,
          MvPowerSeries.coeff (Finsupp.single 1 1) G]] ≠ 0 ∧
      PowerSeries.constantCoeff τ = 0 ∧ PowerSeries.coeff 1 τ ≠ 0 ∧
      F.subst ![φ, ψ] = τ ^ 2 ∧ G.subst ![φ, ψ] = τ ^ 3 := by
  let u₀ := PowerSeries.constantCoeff u
  let ε : ℝ := if 0 < u₀ then 1 else -1
  have hε_ne : ε ≠ 0 := by dsimp [ε]; split_ifs <;> norm_num
  have hεu_pos : 0 < ε * u₀ := by
    dsimp [ε]; split_ifs with h
    · simpa using h
    · exact mul_pos_of_neg_of_neg (by norm_num) (lt_of_le_of_ne (not_lt.mp h) hu)
  let c : ℝ := √(ε * u₀)
  have hc_ne : c ≠ 0 := (Real.sqrt_pos.mpr hεu_pos).ne'
  obtain ⟨S, R, hS0, hS1, hS_sq, hR0, -, hRS, hψ₁_dvd3, hψ₁_coeff3⟩ :=
    exists_param_pow_eq_and_inv (n := 2) (by norm_num) hφ hψ hv hc_ne (by
      rw [map_mul, PowerSeries.constantCoeff_C, Real.sq_sqrt hεu_pos.le] :
        PowerSeries.constantCoeff (PowerSeries.C ε * u) = c ^ 2)
  let ψ₁ : PowerSeries ℝ := ψ.subst R
  have hψ₁_sub : ψ₁.subst S = ψ := by
    rw [← subst_subst_assoc ψ R S hR0 hS0, hRS, PowerSeries.X_subst]
  have hψ₁_012 := PowerSeries.X_pow_dvd_iff.mp hψ₁_dvd3
  let E₀ : PowerSeries ℝ := PowerSeries.mk fun k ↦ PowerSeries.coeff (2 * k) ψ₁
  let O₀ : PowerSeries ℝ := PowerSeries.mk fun k ↦ PowerSeries.coeff (2 * k + 1) ψ₁
  obtain ⟨A, hA⟩ : PowerSeries.X ^ 2 ∣ E₀ := PowerSeries.X_pow_dvd_iff.mpr fun k hk ↦ by
    interval_cases k
    · simpa [E₀] using hψ₁_012 0 (by decide)
    · simpa [E₀] using hψ₁_012 2 (by decide)
  obtain ⟨B, hB⟩ : PowerSeries.X ∣ O₀ :=
    PowerSeries.X_dvd_iff.mpr (by simpa [O₀] using hψ₁_012 1 (by decide))
  have hB0 : PowerSeries.constantCoeff B ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_succ_X_mul 0 B, ← hB]
    simpa [O₀] using hψ₁_coeff3
  let Binv : PowerSeries ℝ := B⁻¹
  have hB_inv : B * Binv = 1 := PowerSeries.mul_inv_cancel B hB0
  have hψ_in_S : ψ = (S ^ 2) ^ 2 * A.subst (S ^ 2) + S ^ 3 * B.subst (S ^ 2) := by
    have hX2 : PowerSeries.HasSubst (PowerSeries.X ^ 2 : PowerSeries ℝ) := .X_pow (by decide)
    have hS_hs : PowerSeries.HasSubst S := .of_constantCoeff_zero' hS0
    have hsub := congrArg (PowerSeries.subst S) (show ψ₁ = (PowerSeries.X ^ 2) ^ 2 *
        A.subst (PowerSeries.X ^ 2) + PowerSeries.X ^ 3 * B.subst (PowerSeries.X ^ 2) by
      conv_lhs => rw [powerSeries_even_odd_decomp ψ₁]
      change E₀.subst (PowerSeries.X ^ 2) + PowerSeries.X * O₀.subst (PowerSeries.X ^ 2) = _
      rw [hA, hB, PowerSeries.subst_mul hX2, PowerSeries.subst_pow hX2, PowerSeries.subst_X hX2,
        PowerSeries.subst_mul hX2, PowerSeries.subst_X hX2]; ring)
    rwa [hψ₁_sub, PowerSeries.subst_add hS_hs, PowerSeries.subst_mul hS_hs,
      PowerSeries.subst_mul hS_hs, PowerSeries.subst_pow hS_hs, PowerSeries.subst_pow hS_hs,
      PowerSeries.subst_pow hS_hs, PowerSeries.subst_X hS_hs,
      PowerSeries.subst_comp_subst_apply hX2 hS_hs, PowerSeries.subst_comp_subst_apply hX2 hS_hs,
      PowerSeries.subst_pow hS_hs, PowerSeries.subst_X hS_hs] at hsub
  let F : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.C ε * MvPowerSeries.X 0
  let G : MvPowerSeries (Fin 2) ℝ := (MvPowerSeries.X 1 - F ^ 2 * A.subst F) * Binv.subst F
  have hF0 : MvPowerSeries.constantCoeff F = 0 := by simp [F]
  have hG0 : MvPowerSeries.constantCoeff G = 0 := by simp [G, hF0]
  have h01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
    simpa using congrArg (· (0 : Fin 2)) h
  have hG_lin0 : MvPowerSeries.coeff (Finsupp.single 0 1) G = 0 := by
    rw [coeff_single_one_mul_of_constantCoeff_zero (by simp [hF0]), map_sub,
      coeff_single_one_mul_of_constantCoeff_zero (by simp [hF0]),
      coeff_single_one_pow_ge_two hF0 le_rfl, zero_mul, sub_zero, MvPowerSeries.coeff_X,
      ite_eq_right_iff.mpr fun h ↦ absurd h h01, zero_mul]
  have hG_lin1 : MvPowerSeries.coeff (Finsupp.single 1 1) G = (PowerSeries.constantCoeff B)⁻¹ := by
    rw [coeff_single_one_mul_of_constantCoeff_zero (by simp [hF0]), map_sub,
      coeff_single_one_mul_of_constantCoeff_zero (by simp [hF0]),
      coeff_single_one_pow_ge_two hF0 le_rfl, zero_mul, sub_zero, MvPowerSeries.coeff_X,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, constantCoeff_powerSeries_subst_mv hF0]
    simp [Binv]
  have hdet : Matrix.det ![![MvPowerSeries.coeff (Finsupp.single 0 1) F,
      MvPowerSeries.coeff (Finsupp.single 1 1) F],
    ![MvPowerSeries.coeff (Finsupp.single 0 1) G,
      MvPowerSeries.coeff (Finsupp.single 1 1) G]] ≠ 0 := by
    suffices ε * (PowerSeries.constantCoeff B)⁻¹ ≠ 0 by
      simpa [Matrix.det_fin_two ![![_, _], ![_, _]], F, hG_lin0, hG_lin1] using this
    exact mul_ne_zero hε_ne (inv_ne_zero hB0)
  have hφ0 : PowerSeries.constantCoeff φ = 0 := by simp [hφ]
  have hψ0 : PowerSeries.constantCoeff ψ = 0 := by simp [hψ]
  have h_sub : MvPowerSeries.HasSubst ![φ, ψ] :=
    MvPowerSeries.hasSubst_finTwo (.of_constantCoeff_zero' hφ0) (.of_constantCoeff_zero' hψ0)
  have hF_eval : F.subst ![φ, ψ] = S ^ 2 := by
    rw [MvPowerSeries.subst_mul h_sub, MvPowerSeries.subst_C, MvPowerSeries.subst_X h_sub]
    exact hS_sq.symm
  have hG_eval : G.subst ![φ, ψ] = S ^ 3 := by
    have hF_hs : PowerSeries.HasSubst F := .of_constantCoeff_zero hF0
    have hS2_hs : PowerSeries.HasSubst (S ^ 2 : PowerSeries ℝ) :=
      .of_constantCoeff_zero' (by simp [hS0])
    rw [MvPowerSeries.subst_mul h_sub, MvPowerSeries.subst_sub h_sub,
      MvPowerSeries.subst_X h_sub, MvPowerSeries.subst_mul h_sub,
      MvPowerSeries.subst_pow h_sub, MvPowerSeries.subst_powerSeriesSubst h_sub hF_hs,
      MvPowerSeries.subst_powerSeriesSubst h_sub hF_hs, hF_eval]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hψ_in_S, add_sub_cancel_left, mul_assoc, ← PowerSeries.subst_mul hS2_hs, hB_inv,
      PowerSeries.subst_one, mul_one]
  exact ⟨F, G, S, hF0, hG0, hdet, hS0, hS1 ▸ hc_ne, hF_eval, hG_eval⟩

private lemma powerSeries_mod_three_decomp (η : PowerSeries ℝ)
    (h03 : ∀ k < 4, PowerSeries.coeff k η = 0)
    (h4 : PowerSeries.coeff 4 η = 1) (h5 : PowerSeries.coeff 5 η = 0) :
    η = PowerSeries.X ^ 4 +
      PowerSeries.X ^ 6 * (PowerSeries.mk fun m ↦ PowerSeries.coeff (3 * m + 6) η).subst
        (PowerSeries.X ^ 3) +
      PowerSeries.X ^ 7 * (PowerSeries.mk fun m ↦ PowerSeries.coeff (3 * m + 7) η).subst
        (PowerSeries.X ^ 3) +
      PowerSeries.X ^ 8 * (PowerSeries.mk fun m ↦ PowerSeries.coeff (3 * m + 8) η).subst
        (PowerSeries.X ^ 3) := by
  ext k
  simp only [map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow,
    PowerSeries.coeff_subst_X_pow (by decide : (3 : ℕ) ≠ 0), Algebra.algebraMap_self,
    RingHom.id_apply, PowerSeries.coeff_mk]
  rcases lt_or_ge k 9 with hk9 | hk9
  · interval_cases k <;>
      simp [h03 0 (by decide), h03 1 (by decide), h03 2 (by decide), h03 3 (by decide), h4, h5]
  · have hd0 : ∀ n, 3 ∣ 3 * n := fun n ↦ ⟨n, rfl⟩
    have hnd1 : ∀ n, ¬ 3 ∣ 3 * n + 1 := fun n ⟨q, hq⟩ ↦ by omega
    have hnd2 : ∀ n, ¬ 3 ∣ 3 * n + 2 := fun n ⟨q, hq⟩ ↦ by omega
    obtain ⟨m, rfl | rfl | rfl⟩ :
        ∃ m, k = 3 * m + 9 ∨ k = 3 * m + 10 ∨ k = 3 * m + 11 := ⟨(k - 9) / 3, by omega⟩
    · have h6 : 3 * m + 9 - 6 = 3 * (m + 1) := by omega
      have h7 : 3 * m + 9 - 7 = 3 * m + 2 := by omega
      have h8 : 3 * m + 9 - 8 = 3 * m + 1 := by omega
      simp [h6, h7, h8, hd0, hnd1, hnd2]; ring_nf
    · have h6 : 3 * m + 10 - 6 = 3 * (m + 1) + 1 := by omega
      have h7 : 3 * m + 10 - 7 = 3 * (m + 1) := by omega
      have h8 : 3 * m + 10 - 8 = 3 * m + 2 := by omega
      simp [h6, h7, h8, hd0, hnd1, hnd2]; ring_nf
    · have h6 : 3 * m + 11 - 6 = 3 * (m + 1) + 2 := by omega
      have h7 : 3 * m + 11 - 7 = 3 * (m + 1) + 1 := by omega
      have h8 : 3 * m + 11 - 8 = 3 * (m + 1) := by omega
      simp [h6, h7, h8, hd0, hnd1, hnd2]; ring_nf

/-- Formal normal form for a cusp of order three: any pair `(φ, ψ) = (X^3 u, X^4 v)` with nonzero
constant terms of `u, v` is formally equivalent to `(τ^3, τ^4)`. -/
theorem cuspOrderThree_formalNormalForm {φ ψ u v : PowerSeries ℝ}
    (hφ : φ = PowerSeries.X ^ 3 * u) (hψ : ψ = PowerSeries.X ^ 4 * v)
    (hu : PowerSeries.constantCoeff u ≠ 0) (hv : PowerSeries.constantCoeff v ≠ 0) :
    ∃ (F G : MvPowerSeries (Fin 2) ℝ) (τ : PowerSeries ℝ),
      MvPowerSeries.constantCoeff F = 0 ∧ MvPowerSeries.constantCoeff G = 0 ∧
      Matrix.det ![![MvPowerSeries.coeff (Finsupp.single 0 1) F,
          MvPowerSeries.coeff (Finsupp.single 1 1) F],
        ![MvPowerSeries.coeff (Finsupp.single 0 1) G,
          MvPowerSeries.coeff (Finsupp.single 1 1) G]] ≠ 0 ∧
      PowerSeries.constantCoeff τ = 0 ∧ PowerSeries.coeff 1 τ ≠ 0 ∧
      F.subst ![φ, ψ] = τ ^ 3 ∧ G.subst ![φ, ψ] = τ ^ 4 := by
  obtain ⟨c, hc_ne, hc_cube⟩ := exists_odd_pow_eq_real (by decide : Odd 3)
    (PowerSeries.constantCoeff u) hu
  obtain ⟨S, R, hS0, hS1, hS_cube, hR0, -, hRS, hψ₁_dvd4, hψ₁_coeff4⟩ :=
    exists_param_pow_eq_and_inv (n := 3) (by norm_num) hφ hψ hv hc_ne (by
      simpa using hc_cube.symm : PowerSeries.constantCoeff (PowerSeries.C 1 * u) = c ^ 3)
  simp only [map_one, one_mul] at hS_cube
  let ψ₁ : PowerSeries ℝ := ψ.subst R
  have hψ₁_sub : ψ₁.subst S = ψ := by
    rw [← subst_subst_assoc ψ R S hR0 hS0, hRS, PowerSeries.X_subst]
  let b₀ := PowerSeries.coeff 4 ψ₁
  have hb₀_ne : b₀ ≠ 0 := hψ₁_coeff4
  let ψ₂ : PowerSeries ℝ := PowerSeries.C b₀⁻¹ * ψ₁
  obtain ⟨b', hb'⟩ : PowerSeries.X ^ 4 ∣ ψ₂ := hψ₁_dvd4.mul_left _
  have hb'0 : PowerSeries.constantCoeff b' = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simpa [PowerSeries.coeff_X_pow_mul', ψ₂, b₀, inv_mul_cancel₀ hb₀_ne] using
      (congrArg (PowerSeries.coeff 4) hb').symm
  let c₁ : ℝ := PowerSeries.coeff 5 ψ₂
  let μ : ℝ := (3 / 4 : ℝ) * c₁
  let g : PowerSeries ℝ := 1 + PowerSeries.C μ * PowerSeries.X * b'
  obtain ⟨w₁, hw₁_cube, hw₁_c⟩ := PowerSeries.exists_pow_eq_of_constantCoeff_eq_pow
    (n := 3) (by norm_num) one_ne_zero (by simp [g] : PowerSeries.constantCoeff g = 1 ^ 3)
  have hw₁_1 : PowerSeries.coeff 1 w₁ = μ / 3 := by
    have hc1 := congrArg (PowerSeries.coeff 1) hw₁_cube
    rw [coeff_one_pow_of_constantCoeff_one w₁ hw₁_c 3] at hc1
    have hg1 : PowerSeries.coeff 1 g = μ := by
      dsimp [g]
      rw [map_add, PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
        zero_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hb'0, mul_one]
    norm_num at hc1; linarith
  let T₀ : PowerSeries ℝ := PowerSeries.X * w₁
  have hT₀0 : PowerSeries.constantCoeff T₀ = 0 := by simp [T₀]
  have hT₀1 : PowerSeries.coeff 1 T₀ = 1 := by simp [T₀, hw₁_c]
  have hT₀2 : PowerSeries.coeff 2 T₀ = μ / 3 := by
    dsimp [T₀]; rw [PowerSeries.coeff_succ_X_mul 1 w₁, hw₁_1]
  have hT₀_unit : IsUnit (PowerSeries.coeff 1 T₀) := hT₀1 ▸ isUnit_one
  have hT₀_cube : T₀ ^ 3 = PowerSeries.X ^ 3 + PowerSeries.C μ * ψ₂ := by
    rw [show T₀ ^ 3 = PowerSeries.X ^ 3 * w₁ ^ 3 by simp [T₀]; ring, hw₁_cube]
    simp [g, hb']; ring
  let τ : PowerSeries ℝ := T₀.subst S
  have hτ0 : PowerSeries.constantCoeff τ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_subst_eq_sum_range _ hS0]
    simp [hT₀0, hS0]
  have hτ1 : PowerSeries.coeff 1 τ = c := by
    rw [PowerSeries.coeff_one_subst hS0, Algebra.algebraMap_self, RingHom.id_apply, hT₀1, hS1,
      one_mul]
  let T₀inv := T₀.substInvOfIsUnit hT₀_unit
  have hT₀inv0 : PowerSeries.constantCoeff T₀inv = 0 := T₀.constantCoeff_substInvOfIsUnit hT₀_unit
  have hT₀inv1 : PowerSeries.coeff 1 T₀inv = 1 := by
    rw [PowerSeries.coeff_one_substInvOfIsUnit]; simp [hT₀1]
  have hT₀inv_subL : T₀inv.subst T₀ = PowerSeries.X := T₀.subst_substInvOfIsUnit_left hT₀0 hT₀_unit
  have hT₀inv_subR : T₀.subst T₀inv = PowerSeries.X := T₀.subst_substInvOfIsUnit_right hT₀0 hT₀_unit
  obtain ⟨U, hU⟩ := PowerSeries.X_dvd_iff.mpr hT₀inv0
  have hU0 : PowerSeries.constantCoeff U = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_succ_X_mul 0 U,
      ← hU, hT₀inv1]
  have hT₀inv2 : PowerSeries.coeff 2 T₀inv = -(μ / 3) := by
    have hc2 := congrArg (PowerSeries.coeff 2) hT₀inv_subR
    rw [PowerSeries.coeff_subst_eq_sum_range T₀ hT₀inv0 2, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at hc2
    have hsq2 : PowerSeries.coeff 2 (T₀inv ^ 2) = 1 := by
      rw [hU, mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
        Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hU0, one_pow]
    have hT₀_c0 : PowerSeries.coeff 0 T₀ = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hT₀0]
    simp only [hT₀_c0, hT₀1, hT₀2, hsq2, pow_one, smul_eq_mul, zero_mul, zero_add, one_mul, mul_one,
      PowerSeries.coeff_X, show (2 : ℕ) ≠ 1 by decide, ite_false] at hc2
    linarith
  have hU1 : PowerSeries.coeff 1 U = -(μ / 3) := by
    rw [← PowerSeries.coeff_succ_X_mul 1 U, ← hU, hT₀inv2]
  let η : PowerSeries ℝ := ψ₂.subst T₀inv
  have hS_hs : PowerSeries.HasSubst S := .of_constantCoeff_zero' hS0
  have hη_sub : η.subst τ = PowerSeries.C b₀⁻¹ * ψ := by
    calc η.subst τ = PowerSeries.subst S (η.subst T₀) := subst_subst_assoc η T₀ S hT₀0 hS0
      _ = ψ₂.subst S := congrArg (PowerSeries.subst S)
          ((subst_subst_assoc ψ₂ T₀inv T₀ hT₀inv0 hT₀0).symm.trans
            (by rw [hT₀inv_subL, PowerSeries.X_subst]))
      _ = PowerSeries.C b₀⁻¹ * ψ := by
          dsimp only [ψ₂]; rw [PowerSeries.subst_mul hS_hs, PowerSeries.subst_C, hψ₁_sub]; rfl
  have hη_03 : ∀ k < 4, PowerSeries.coeff k η = 0 :=
    PowerSeries.X_pow_dvd_iff.mp (PowerSeries.X_pow_dvd_subst hT₀inv0 (hb' ▸ dvd_mul_right _ _))
  have hψ₂_03 : ∀ k < 4, PowerSeries.coeff k ψ₂ = 0 :=
    PowerSeries.X_pow_dvd_iff.mp (hb' ▸ dvd_mul_right _ _)
  have hψ₂_4 : PowerSeries.coeff 4 ψ₂ = 1 := by
    simpa [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_zero_eq_constantCoeff_apply, hb'0] using
      congrArg (PowerSeries.coeff 4) hb'
  have hη4 : PowerSeries.coeff 4 η = 1 := by
    rw [PowerSeries.coeff_subst_eq_mul_pow hT₀inv0 (PowerSeries.nat_le_order _ 4 hψ₂_03),
      Algebra.algebraMap_self, RingHom.id_apply, hT₀inv1, one_pow, mul_one, hψ₂_4]
  have hη5 : PowerSeries.coeff 5 η = 0 := by
    change PowerSeries.coeff 5 (ψ₂.subst T₀inv) = 0
    rw [PowerSeries.coeff_subst_eq_sum_range ψ₂ hT₀inv0 5, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have hc5_4 : PowerSeries.coeff 5 (T₀inv ^ 4) = 4 * -(μ / 3) := by
      rw [hU, mul_pow, PowerSeries.coeff_X_pow_mul',
        ite_eq_left_iff.mpr fun h ↦ absurd (by decide : 4 ≤ 5) h,
        show 5 - 4 = 1 by rfl, coeff_one_pow_of_constantCoeff_one U hU0 4, hU1]; norm_num
    have hc5_5 : PowerSeries.coeff 5 (T₀inv ^ 5) = 1 := by
      rw [hU, mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h,
        Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hU0, one_pow]
    simp only [hψ₂_03 0 (by decide), hψ₂_03 1 (by decide), hψ₂_03 2 (by decide),
      hψ₂_03 3 (by decide), hψ₂_4, smul_eq_mul, zero_mul, zero_add, one_mul, hc5_4, hc5_5]
    change 4 * -(μ / 3) + c₁ * 1 = 0; dsimp [μ]; ring
  let A : PowerSeries ℝ := PowerSeries.mk fun m ↦ PowerSeries.coeff (3 * m + 6) η
  let B : PowerSeries ℝ := PowerSeries.mk fun m ↦ PowerSeries.coeff (3 * m + 7) η
  let C : PowerSeries ℝ := PowerSeries.mk fun m ↦ PowerSeries.coeff (3 * m + 8) η
  have hη_decomp := powerSeries_mod_three_decomp η hη_03 hη4 hη5
  let F : MvPowerSeries (Fin 2) ℝ :=
    MvPowerSeries.X 0 + MvPowerSeries.C (μ * b₀⁻¹) * MvPowerSeries.X 1
  let Q : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.C b₀⁻¹ * MvPowerSeries.X 1
  have hF0 : MvPowerSeries.constantCoeff F = 0 := by simp [F]
  have hQ0 : MvPowerSeries.constantCoeff Q = 0 := by simp [Q]
  let α : MvPowerSeries (Fin 2) ℝ := 1 + F * B.subst F
  let β : MvPowerSeries (Fin 2) ℝ := C.subst F
  let γ₀ : MvPowerSeries (Fin 2) ℝ := F ^ 2 * A.subst F - Q
  have hα0 : MvPowerSeries.constantCoeff α = 1 := by simp [α, hF0]
  have hγ₀0 : MvPowerSeries.constantCoeff γ₀ = 0 := by simp [γ₀, hF0, hQ0]
  let αinv : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.invOfUnit α 1
  have hα_inv : α * αinv = 1 := MvPowerSeries.mul_invOfUnit α 1 (by simp [hα0])
  let Δ : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.C (-4 : ℝ) * β * γ₀ * αinv ^ 2
  have hΔ0 : MvPowerSeries.constantCoeff Δ = 0 := by simp [Δ, hγ₀0]
  have hΔ_hs : PowerSeries.HasSubst Δ := .of_constantCoeff_zero hΔ0
  let sqrtOnePlusΔ : MvPowerSeries (Fin 2) ℝ := (PowerSeries.binomialSeries ℝ (1 / 2 : ℚ)).subst Δ
  have hsqrt_sq : sqrtOnePlusΔ ^ 2 = 1 + Δ := by
    have hhalf : (1 / 2 : ℚ) + (1 / 2 : ℚ) = ((1 : ℕ) : ℚ) := by norm_num
    rw [sq, ← PowerSeries.subst_mul hΔ_hs, ← PowerSeries.binomialSeries_add, hhalf,
      PowerSeries.binomialSeries_nat, pow_one, PowerSeries.subst_add hΔ_hs,
      PowerSeries.subst_one, PowerSeries.subst_X hΔ_hs]
  have hsqrt0 : MvPowerSeries.constantCoeff sqrtOnePlusΔ = 1 := by
    rw [constantCoeff_powerSeries_subst_mv hΔ0, PowerSeries.binomialSeries_constantCoeff]
  let two : ℝˣ := Units.mk0 2 (by norm_num)
  let denInv : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.invOfUnit (1 + sqrtOnePlusΔ) two
  have hden_inv : (1 + sqrtOnePlusΔ) * denInv = 1 :=
    MvPowerSeries.mul_invOfUnit (1 + sqrtOnePlusΔ) two (by
      simp only [map_add, map_one, hsqrt0]; norm_num [two])
  let G : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.C (-2 : ℝ) * γ₀ * αinv * denInv
  have hG0 : MvPowerSeries.constantCoeff G = 0 := by simp [G, hγ₀0]
  have hG_quad : β * G ^ 2 + α * G + γ₀ = 0 := by
    have hmul_den : (β * G ^ 2 + α * G + γ₀) * (1 + sqrtOnePlusΔ) ^ 2 = 0 := by
      have hd1 : denInv * (1 + sqrtOnePlusΔ) = 1 := (mul_comm _ _).trans hden_inv
      have hC4 : (MvPowerSeries.C (-2 : ℝ) : MvPowerSeries (Fin 2) ℝ) ^ 2 = MvPowerSeries.C 4 := by
        rw [← map_pow]; norm_num
      calc (β * G ^ 2 + α * G + γ₀) * (1 + sqrtOnePlusΔ) ^ 2
          = β * (MvPowerSeries.C (-2 : ℝ) * γ₀ * αinv * (denInv * (1 + sqrtOnePlusΔ))) ^ 2 +
            (α * αinv) * (MvPowerSeries.C (-2 : ℝ) * γ₀) * (denInv * (1 + sqrtOnePlusΔ)) *
              (1 + sqrtOnePlusΔ) + γ₀ * (1 + 2 * sqrtOnePlusΔ + sqrtOnePlusΔ ^ 2) := by
              dsimp [G]; ring
        _ = MvPowerSeries.C (4 : ℝ) * β * γ₀ ^ 2 * αinv ^ 2 +
            MvPowerSeries.C (-2 : ℝ) * γ₀ * (1 + sqrtOnePlusΔ) +
            γ₀ * (2 + 2 * sqrtOnePlusΔ + Δ) := by
              rw [hd1, hα_inv, hsqrt_sq]; simp only [mul_pow, one_pow, hC4]; ring
        _ = 0 := by
              dsimp only [Δ]
              rw [show MvPowerSeries.C (-4 : ℝ) = -MvPowerSeries.C 4 by simp,
                show MvPowerSeries.C (-2 : ℝ) = -MvPowerSeries.C 2 by simp,
                show (2 : MvPowerSeries (Fin 2) ℝ) = MvPowerSeries.C 2 from
                  (map_ofNat MvPowerSeries.C 2).symm]
              ring
    have hunit_den : IsUnit ((1 + sqrtOnePlusΔ) ^ 2) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, map_pow, map_add, map_one, hsqrt0]; norm_num
    exact hunit_den.mul_left_eq_zero.mp hmul_den
  have h01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
    simpa using congrArg (· (0 : Fin 2)) h
  have hG_lin : ∀ i : Fin 2,
      MvPowerSeries.coeff (Finsupp.single i 1) G = MvPowerSeries.coeff (Finsupp.single i 1) Q := by
    intro i
    rw [show G = γ₀ * (MvPowerSeries.C (-2 : ℝ) * αinv * denInv) by dsimp [G]; ring,
      coeff_single_one_mul_of_constantCoeff_zero hγ₀0, map_sub,
      coeff_single_one_mul_of_constantCoeff_zero (by simp [hF0]),
      coeff_single_one_pow_ge_two hF0 le_rfl, zero_mul, zero_sub,
      map_mul MvPowerSeries.constantCoeff, map_mul MvPowerSeries.constantCoeff,
      MvPowerSeries.constantCoeff_C]
    simp [αinv, denInv, two]
  have hdet : Matrix.det ![![MvPowerSeries.coeff (Finsupp.single 0 1) F,
      MvPowerSeries.coeff (Finsupp.single 1 1) F],
    ![MvPowerSeries.coeff (Finsupp.single 0 1) G,
      MvPowerSeries.coeff (Finsupp.single 1 1) G]] ≠ 0 := by
    have hF0' : MvPowerSeries.coeff (Finsupp.single 0 1) F = 1 := by
      simp [F, mul_assoc, MvPowerSeries.coeff_X, h01]
    have hQ0' : MvPowerSeries.coeff (Finsupp.single 0 1) Q = 0 := by
      simp [Q, MvPowerSeries.coeff_X, h01]
    have hQ1' : MvPowerSeries.coeff (Finsupp.single 1 1) Q = b₀⁻¹ := by
      simp [Q, MvPowerSeries.coeff_X]
    rw [Matrix.det_fin_two ![![_, _], ![_, _]], hG_lin 0, hG_lin 1, hF0', hQ0', hQ1']
    simp [inv_ne_zero hb₀_ne]
  have hφ0 : PowerSeries.constantCoeff φ = 0 := by simp [hφ]
  have hψ0 : PowerSeries.constantCoeff ψ = 0 := by simp [hψ]
  have h_sub : MvPowerSeries.HasSubst ![φ, ψ] :=
    MvPowerSeries.hasSubst_finTwo (.of_constantCoeff_zero' hφ0) (.of_constantCoeff_zero' hψ0)
  have hF_hs : PowerSeries.HasSubst F := .of_constantCoeff_zero hF0
  have hF_eval : F.subst ![φ, ψ] = τ ^ 3 := by
    dsimp only [F]
    rw [MvPowerSeries.subst_add h_sub, MvPowerSeries.subst_X h_sub,
      MvPowerSeries.subst_mul h_sub, MvPowerSeries.subst_C, MvPowerSeries.subst_X h_sub]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [map_mul, mul_assoc, ← hψ₁_sub]
    change φ + PowerSeries.C μ * (PowerSeries.C b₀⁻¹ * ψ₁.subst S) = T₀.subst S ^ 3
    rw [← PowerSeries.subst_pow hS_hs, hT₀_cube, PowerSeries.subst_add hS_hs,
      PowerSeries.subst_pow hS_hs, PowerSeries.subst_X hS_hs, hS_cube]
    dsimp only [ψ₂]
    rw [PowerSeries.subst_mul hS_hs, PowerSeries.subst_mul hS_hs, PowerSeries.subst_C,
      PowerSeries.subst_C]; rfl
  have hQ_eval : Q.subst ![φ, ψ] = η.subst τ := by
    dsimp only [Q]
    rw [MvPowerSeries.subst_mul h_sub, MvPowerSeries.subst_C, MvPowerSeries.subst_X h_sub]
    simp only [Matrix.cons_val_one]; exact hη_sub.symm
  let σ : MvPowerSeries (Fin 2) ℝ →ₐ[ℝ] PowerSeries ℝ := MvPowerSeries.substAlgHom h_sub
  have hσ_eq : ∀ H : MvPowerSeries (Fin 2) ℝ, σ H = H.subst ![φ, ψ] := fun H ↦
    congrFun (MvPowerSeries.coe_substAlgHom h_sub) H
  have hτ_hs : PowerSeries.HasSubst τ := .of_constantCoeff_zero' hτ0
  have hG_eval_quad : σ β * (σ G) ^ 2 + σ α * σ G + σ γ₀ = 0 := by
    simpa only [map_add, map_mul, map_pow, map_zero] using congrArg σ hG_quad
  have hτ4_quad : σ β * (τ ^ 4) ^ 2 + σ α * (τ ^ 4) + σ γ₀ = 0 := by
    have hα_ev : σ α = 1 + τ ^ 3 * B.subst (τ ^ 3) := by
      dsimp only [α]
      rw [map_add, map_one, map_mul, hσ_eq, hσ_eq,
        MvPowerSeries.subst_powerSeriesSubst h_sub hF_hs, hF_eval]
    have hβ_ev : σ β = C.subst (τ ^ 3) := by
      rw [hσ_eq]; dsimp only [β]
      rw [MvPowerSeries.subst_powerSeriesSubst h_sub hF_hs, hF_eval]
    have hγ₀_ev : σ γ₀ = (τ ^ 3) ^ 2 * A.subst (τ ^ 3) - η.subst τ := by
      rw [hσ_eq]; dsimp only [γ₀]
      rw [MvPowerSeries.subst_sub h_sub, MvPowerSeries.subst_mul h_sub,
        MvPowerSeries.subst_pow h_sub, MvPowerSeries.subst_powerSeriesSubst h_sub hF_hs,
        hF_eval, hQ_eval]
    have hη_τ : η.subst τ = τ ^ 4 + τ ^ 6 * A.subst (τ ^ 3) + τ ^ 7 * B.subst (τ ^ 3) +
        τ ^ 8 * C.subst (τ ^ 3) := by
      let θ : PowerSeries ℝ →ₐ[ℝ] PowerSeries ℝ := PowerSeries.substAlgHom hτ_hs
      have hX3 : PowerSeries.HasSubst (PowerSeries.X ^ 3 : PowerSeries ℝ) := .X_pow (by decide)
      have hsub : ∀ p : PowerSeries ℝ, θ (p.subst (PowerSeries.X ^ 3)) = p.subst (τ ^ 3) :=
        fun p ↦ by
          rw [PowerSeries.coe_substAlgHom, PowerSeries.subst_comp_subst_apply hX3 hτ_hs,
            PowerSeries.subst_pow hτ_hs, PowerSeries.subst_X hτ_hs]
      simpa only [θ, PowerSeries.coe_substAlgHom, map_add, map_mul, map_pow,
        PowerSeries.substAlgHom_X, hsub] using congrArg θ hη_decomp
    rw [hα_ev, hβ_ev, hγ₀_ev, hη_τ]; ring
  have hdiff : (σ β * (σ G + τ ^ 4) + σ α) * (σ G - τ ^ 4) = 0 := by
    linear_combination hG_eval_quad - hτ4_quad
  have hunit_fac : IsUnit (σ β * (σ G + τ ^ 4) + σ α) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have h0_fin : ∀ i : Fin 2, MvPowerSeries.constantCoeff (![φ, ψ] i) = 0 := fun i ↦ by
      fin_cases i
      · exact hφ0
      · exact hψ0
    have hc_α : PowerSeries.constantCoeff (σ α) = 1 := by
      rw [hσ_eq]
      exact (MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero h_sub h0_fin α).trans hα0
    have hc_G : PowerSeries.constantCoeff (σ G) = 0 := by
      rw [hσ_eq]
      exact (MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero h_sub h0_fin G).trans hG0
    have hcc : PowerSeries.constantCoeff (σ β * (σ G + τ ^ 4) + σ α) = 1 := by
      change MvPowerSeries.constantCoeff (σ β * (σ G + τ ^ 4) + σ α) = 1
      rw [map_add, map_mul, map_add, map_pow]
      change MvPowerSeries.constantCoeff (σ β) * (PowerSeries.constantCoeff (σ G) +
        PowerSeries.constantCoeff τ ^ 4) + PowerSeries.constantCoeff (σ α) = 1
      rw [hc_G, hτ0, hc_α]; simp
    rw [hcc]; exact isUnit_one
  have hG_eval : G.subst ![φ, ψ] = τ ^ 4 := by
    rw [← hσ_eq]; exact sub_eq_zero.mp (hunit_fac.mul_right_eq_zero.mp hdiff)
  exact ⟨F, G, τ, hF0, hG0, hdet, hτ0, hτ1 ▸ hc_ne, hF_eval, hG_eval⟩

end Papers.arxiv_2512_22943

end
