module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Yu. Bunkova, "Polynomial vector fields
   in $\mathbb{C}^\infty$ determining differentiation of hyperelliptic functions of any genus",
   arXiv:2512.14605, https://arxiv.org/abs/2512.14605. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.LaurentSeries.CoeffDerivation
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RingTheory.HahnSeries.PowerSeries
public import Mathlib.RingTheory.LaurentSeries
public import Papers.arxiv_2512_14605.Defs
public import Papers.arxiv_2512_14605.DirectLimitSpace
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generating Functions and Polynomial Invariants $\lambda_{2j+2}$

This module formalizes the generating series ${\bf b}_1(\xi), {\bf b}_2(\xi), {\bf b}_3(\xi)$
and ${\bf m}(\xi) = \xi^{-1} + \sum_{j=1}^\infty \lambda_{2j+2} \xi^j$ in the formal Laurent
series ring over `CoordPoly R`, proves the action of the derivations $\mathcal{D}_1$ and
$\mathcal{D}_{2r+1}$ on these generating series, establishes the invariant theorem
$\mathcal{D}_k(\lambda_{2j+2}) = 0$ for all odd $k \ge 1$ and $j \ge 1$ under standard Lean
axioms, deduces vanishing of directional derivatives along the polynomial vector fields on
$\mathbb{C}^\infty$ and $\mathbb{C}^{3g}$, and computes $\lambda_4$ and $\lambda_6$ explicitly
over $\mathbb{C}$.

## Main declarations

* `Papers.arxiv_2512_14605.SeriesPoly`, `Papers.arxiv_2512_14605.xi`,
  `Papers.arxiv_2512_14605.xiInv`, `Papers.arxiv_2512_14605.bSeries`,
  `Papers.arxiv_2512_14605.genRelRHS`: formal Laurent series in $\xi$ over `CoordPoly R`
  and the generating relation right-hand side.
* `Papers.arxiv_2512_14605.coeff_genRelRHS_of_lt_neg_one`,
  `Papers.arxiv_2512_14605.coeff_genRelRHS_neg_one`,
  `Papers.arxiv_2512_14605.coeff_genRelRHS_zero`: low-degree Laurent coefficients of
  `genRelRHS R`.
* `Papers.arxiv_2512_14605.fourLambdaPoly`, `Papers.arxiv_2512_14605.lambdaPoly`,
  `Papers.arxiv_2512_14605.mSeries`, `Papers.arxiv_2512_14605.four_mul_mSeries_eq`,
  `Papers.arxiv_2512_14605.lambdaPoly_unique`: the polynomial invariants $\lambda_{2j+2}$,
  their generating series ${\bf m}(\xi)$, the defining generating relation, and uniqueness.
* `Papers.arxiv_2512_14605.seriesDerivOne`, `Papers.arxiv_2512_14605.seriesDerivMode`,
  `Papers.arxiv_2512_14605.seriesDerivOp`: coefficientwise lifts of $\mathcal{D}_1$,
  $\mathcal{D}_{2r+1}$, and $\mathcal{D}_k$ to `SeriesPoly R`.
* `Papers.arxiv_2512_14605.seriesDerivOne_bSeries_zero`,
  `Papers.arxiv_2512_14605.seriesDerivOne_bSeries_one`,
  `Papers.arxiv_2512_14605.seriesDerivOne_bSeries_two`,
  `Papers.arxiv_2512_14605.seriesDerivOne_mSeries`: action of $\mathcal{D}_1$ on
  ${\bf b}_i(\xi)$ and ${\bf m}(\xi)$.
* `Papers.arxiv_2512_14605.seriesDerivMode_bSeries_zero`,
  `Papers.arxiv_2512_14605.seriesDerivMode_bSeries_one`,
  `Papers.arxiv_2512_14605.seriesDerivMode_bSeries_two`,
  `Papers.arxiv_2512_14605.seriesDerivMode_mSeries`,
  `Papers.arxiv_2512_14605.seriesDerivOp_mSeries`: action of $\mathcal{D}_{2r+1}$ on
  ${\bf b}_i(\xi)$ and annihilation of ${\bf m}(\xi)$.
* `Papers.arxiv_2512_14605.invthm`, `Papers.arxiv_2512_14605.invthm_complex`,
  `Papers.arxiv_2512_14605.invthm_fourLambda`: annihilation $\mathcal{D}_k(\lambda_{2j+2}) = 0$
  for all odd $k$ and $j \ge 1$.
* `Papers.arxiv_2512_14605.hasDerivAt_evalCInf_lambdaPoly`,
  `Papers.arxiv_2512_14605.hasDerivAt_evalC3_lambdaPoly`: directional derivative vanishing
  along the polynomial vector fields on $\mathbb{C}^\infty$ and $\mathbb{C}^{3g}$.
* `Papers.arxiv_2512_14605.lambdaPoly_one_complex`,
  `Papers.arxiv_2512_14605.lambdaPoly_one_ne_zero`,
  `Papers.arxiv_2512_14605.lambdaPoly_two_complex`,
  `Papers.arxiv_2512_14605.lambdaPoly_two_ne_zero`: explicit formulas and non-triviality
  for $\lambda_4$ and $\lambda_6$ over $\mathbb{C}$.

## Source correspondence

Formalizes Section 1 (`\eqref{L1}`) and Section 3 (`\label{S2}`, `\eqref{U1}`–`\eqref{U3}`, and
Theorem `\label{invthm}`) of `PolyVecFields.tex`
(`arXiv:2512.14605`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_14605

noncomputable section

/-! ### Formal Laurent series over `CoordPoly R` and generating relation -/

/-- Formal Laurent series in the parameter $\xi$ with coefficients in `CoordPoly R`. -/
abbrev SeriesPoly (R : Type*) [CommRing R] := LaurentSeries (CoordPoly R)

/-- The formal Laurent series indeterminate $\xi = \xi^1$. -/
noncomputable def xi (R : Type*) [CommRing R] : SeriesPoly R :=
  HahnSeries.single (1 : ℤ) 1

/-- The inverse formal Laurent series indeterminate $\xi^{-1}$. -/
noncomputable def xiInv (R : Type*) [CommRing R] : SeriesPoly R :=
  HahnSeries.single (-1 : ℤ) 1

/-- Unfolding lemma for `xi`. -/
theorem xi_def (R : Type*) [CommRing R] : xi R = HahnSeries.single (1 : ℤ) 1 := rfl

/-- Unfolding lemma for `xiInv`. -/
theorem xiInv_def (R : Type*) [CommRing R] : xiInv R = HahnSeries.single (-1 : ℤ) 1 := rfl

private lemma xiInv_mul_xi {R : Type*} [CommRing R] : xiInv R * xi R = 1 := by
  rw [xiInv_def, xi_def, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
    ← HahnSeries.C_apply, map_one]

private lemma xiInv_pow {R : Type*} [CommRing R] (r : ℕ) :
    xiInv R ^ r = HahnSeries.single (-(r : ℤ)) 1 := by
  rw [xiInv_def, HahnSeries.single_pow, nsmul_eq_mul, mul_neg_one, one_pow]

private lemma coeff_xiInv_mul {R : Type*} [CommRing R] (f : SeriesPoly R) (m : ℤ) :
    (xiInv R * f).coeff m = f.coeff (m + 1) := by
  rw [xiInv_def, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]

private lemma coeff_mul_xiInv_pow {R : Type*} [CommRing R] (f : SeriesPoly R) (r : ℕ) (m : ℤ) :
    (f * xiInv R ^ r).coeff m = f.coeff (m + r) := by
  rw [xiInv_pow, HahnSeries.coeff_mul_single, mul_one, sub_neg_eq_add]

private lemma coeff_ofPowerSeries_of_lt {A : Type*} [CommRing A] (f : PowerSeries A)
    {m : ℤ} (hm : m < 0) : (HahnSeries.ofPowerSeries ℤ A f).coeff m = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨n, hn⟩; change (n : ℤ) = m at hn; omega

private lemma coeff_ofPowerSeries_nat {A : Type*} [CommRing A] (f : PowerSeries A) (n : ℕ) :
    (HahnSeries.ofPowerSeries ℤ A f).coeff (n : ℤ) = PowerSeries.coeff n f :=
  HahnSeries.ofPowerSeries_apply_coeff f n

/-- Power series part of the generating series ${\bf b}_{i+1}(\xi)$. -/
noncomputable def bPowerSeries (R : Type*) [CommRing R] (i : Fin 3) :
    PowerSeries (CoordPoly R) :=
  PowerSeries.mk fun n : ℕ ↦ match n with | 0 => 0 | n + 1 => bGen R i n

private lemma coeff_bPowerSeries_zero (R : Type*) [CommRing R] (i : Fin 3) :
    PowerSeries.coeff 0 (bPowerSeries R i) = 0 := by rw [bPowerSeries, PowerSeries.coeff_mk]

private lemma coeff_bPowerSeries_succ (R : Type*) [CommRing R] (i : Fin 3) (n : ℕ) :
    PowerSeries.coeff (n + 1) (bPowerSeries R i) = bGen R i n := by
  rw [bPowerSeries, PowerSeries.coeff_mk]

/-- The generating series ${\bf b}_{i+1}(\xi) = \sum_{j=1}^\infty b_{i+1, 2j-1} \xi^j$ in
`SeriesPoly R`. -/
noncomputable def bSeries (R : Type*) [CommRing R] (i : Fin 3) : SeriesPoly R :=
  HahnSeries.ofPowerSeries ℤ (CoordPoly R) (bPowerSeries R i)

/-- Unfolding lemma for `bSeries`. -/
theorem bSeries_def (R : Type*) [CommRing R] (i : Fin 3) :
    bSeries R i = HahnSeries.ofPowerSeries ℤ (CoordPoly R) (bPowerSeries R i) := rfl

/-- Every non-positive Laurent coefficient of `bSeries R i` vanishes. -/
@[simp, grind =]
theorem coeff_bSeries_of_nonpos (R : Type*) [CommRing R] (i : Fin 3) {m : ℤ} (hm : m ≤ 0) :
    (bSeries R i).coeff m = 0 := by
  rw [bSeries_def]
  rcases lt_or_eq_of_le hm with hm_lt | rfl
  · exact coeff_ofPowerSeries_of_lt (bPowerSeries R i) hm_lt
  · exact (coeff_ofPowerSeries_nat (bPowerSeries R i) 0).trans (coeff_bPowerSeries_zero R i)

/-- The $(n + 1)$-st Laurent coefficient of `bSeries R i` is `bGen R i n`. -/
@[simp, grind =]
theorem coeff_bSeries_succ (R : Type*) [CommRing R] (i : Fin 3) (n : ℕ) :
    (bSeries R i).coeff (n + 1 : ℤ) = bGen R i n := by
  have h : (n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [h, bSeries_def, coeff_ofPowerSeries_nat, coeff_bPowerSeries_succ]

/-- For positive `j : ℕ`, the $j$-th Laurent coefficient of `bSeries R i` is `bGen R i (j - 1)`. -/
theorem coeff_bSeries_nat (R : Type*) [CommRing R] (i : Fin 3) (j : ℕ) (hj : 0 < j) :
    (bSeries R i).coeff (j : ℤ) = bGen R i (j - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [Nat.succ_sub_one]; push_cast; exact coeff_bSeries_succ R i n

/-- The right-hand side of the generating relation defining the invariant polynomials
$\lambda_{2j+2}$:
${\bf b}_2(\xi)^2 + 2 {\bf b}_3(\xi) (1 - {\bf b}_1(\xi)) +
4 (\xi^{-1} + 2 b_{1,1}) (1 - {\bf b}_1(\xi))^2$. -/
noncomputable def genRelRHS (R : Type*) [CommRing R] : SeriesPoly R :=
  (bSeries R 1) ^ 2 + 2 * bSeries R 2 * (1 - bSeries R 0) +
    4 * (xiInv R + 2 * HahnSeries.C (bGen R 0 0)) * (1 - bSeries R 0) ^ 2

/-- Unfolding lemma for `genRelRHS`. -/
theorem genRelRHS_def (R : Type*) [CommRing R] :
    genRelRHS R = (bSeries R 1) ^ 2 + 2 * bSeries R 2 * (1 - bSeries R 0) +
      4 * (xiInv R + 2 * HahnSeries.C (bGen R 0 0)) * (1 - bSeries R 0) ^ 2 := rfl

private noncomputable def genRelPS (R : Type*) [CommRing R] : PowerSeries (CoordPoly R) :=
  PowerSeries.X * (bPowerSeries R 1) ^ 2 +
    2 * PowerSeries.X * bPowerSeries R 2 * (1 - bPowerSeries R 0) +
    4 * (1 + 2 * PowerSeries.X * PowerSeries.C (bGen R 0 0)) * (1 - bPowerSeries R 0) ^ 2

private lemma ofPowerSeries_genRelPS_alg {A : Type*} [CommRing A]
    (X XI B0 B1 B2 b11 : A) (hxi : X * XI = 1) :
    X * B1 ^ 2 + 2 * X * B2 * (1 - B0) + 4 * (1 + 2 * X * b11) * (1 - B0) ^ 2 =
      X * (B1 ^ 2 + 2 * B2 * (1 - B0) + 4 * (XI + 2 * b11) * (1 - B0) ^ 2) := by
  calc X * B1 ^ 2 + 2 * X * B2 * (1 - B0) + 4 * (1 + 2 * X * b11) * (1 - B0) ^ 2
      = X * B1 ^ 2 + 2 * X * B2 * (1 - B0) + 4 * (X * XI + 2 * X * b11) * (1 - B0) ^ 2 := by
        rw [hxi]
    _ = X * (B1 ^ 2 + 2 * B2 * (1 - B0) + 4 * (XI + 2 * b11) * (1 - B0) ^ 2) := by ring

private lemma ofPowerSeries_genRelPS (R : Type*) [CommRing R] :
    HahnSeries.ofPowerSeries ℤ (CoordPoly R) (genRelPS R) = xi R * genRelRHS R := by
  rw [genRelPS, genRelRHS_def]
  simp only [map_add, map_mul, map_sub, map_pow, map_one, map_ofNat]
  rw [@HahnSeries.ofPowerSeries_X ℤ (CoordPoly R), @HahnSeries.ofPowerSeries_C ℤ (CoordPoly R),
    ← xi_def, ← bSeries_def, ← bSeries_def, ← bSeries_def]
  exact ofPowerSeries_genRelPS_alg _ _ _ _ _ _ (by rw [mul_comm, xiInv_mul_xi])

private lemma coeff_genRelRHS_eq (R : Type*) [CommRing R] (m : ℤ) :
    (genRelRHS R).coeff m =
      (HahnSeries.ofPowerSeries ℤ (CoordPoly R) (genRelPS R)).coeff (m + 1) := by
  rw [ofPowerSeries_genRelPS, ← coeff_xiInv_mul, ← mul_assoc, xiInv_mul_xi, one_mul]

/-- Every Laurent coefficient of `genRelRHS R` at degree strictly below `-1` vanishes. -/
theorem coeff_genRelRHS_of_lt_neg_one (R : Type*) [CommRing R] {m : ℤ} (hm : m < -1) :
    (genRelRHS R).coeff m = 0 := by
  rw [coeff_genRelRHS_eq]; exact coeff_ofPowerSeries_of_lt (genRelPS R) (by omega)

private lemma coeff_bPS_mul_zero (R : Type*) [CommRing R] (i j : Fin 3) :
    PowerSeries.coeff 0 (bPowerSeries R i * bPowerSeries R j) = 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    coeff_bPowerSeries_zero, zero_mul]

private lemma coeff_bPS_mul_one (R : Type*) [CommRing R] (i j : Fin 3) :
    PowerSeries.coeff 1 (bPowerSeries R i * bPowerSeries R j) = 0 := by
  rw [PowerSeries.coeff_mul]
  simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    coeff_bPowerSeries_zero]
  ring

private lemma coeff_bPS_mul_two (R : Type*) [CommRing R] (i j : Fin 3) :
    PowerSeries.coeff 2 (bPowerSeries R i * bPowerSeries R j) = bGen R i 0 * bGen R j 0 := by
  rw [PowerSeries.coeff_mul]
  simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    coeff_bPowerSeries_zero, coeff_bPowerSeries_succ]
  ring

private lemma coeff_bPS_mul_three (R : Type*) [CommRing R] (i j : Fin 3) :
    PowerSeries.coeff 3 (bPowerSeries R i * bPowerSeries R j) =
      bGen R i 0 * bGen R j 1 + bGen R i 1 * bGen R j 0 := by
  rw [PowerSeries.coeff_mul]
  simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    coeff_bPowerSeries_zero, coeff_bPowerSeries_succ]
  ring

private lemma coeff_zero_one_sub_bPS_sq (R : Type*) [CommRing R] :
    PowerSeries.coeff 0 ((1 - bPowerSeries R 0) ^ 2) = 1 := by
  rw [sub_sq, one_pow, mul_one, sq, map_add, map_sub, PowerSeries.coeff_one, ite_eq_left rfl,
    PowerSeries.coeff_ofNat_mul, coeff_bPowerSeries_zero, coeff_bPS_mul_zero]; ring

private lemma coeff_one_one_sub_bPS_sq (R : Type*) [CommRing R] :
    PowerSeries.coeff 1 ((1 - bPowerSeries R 0) ^ 2) = -2 * bGen R 0 0 := by
  rw [sub_sq, one_pow, mul_one, sq, map_add, map_sub, PowerSeries.coeff_one,
    ite_eq_right (by decide), PowerSeries.coeff_ofNat_mul, coeff_bPowerSeries_succ,
    coeff_bPS_mul_one]; ring

private lemma coeff_two_one_sub_bPS_sq (R : Type*) [CommRing R] :
    PowerSeries.coeff 2 ((1 - bPowerSeries R 0) ^ 2) = (bGen R 0 0) ^ 2 - 2 * bGen R 0 1 := by
  rw [sub_sq, one_pow, mul_one, sq, map_add, map_sub, PowerSeries.coeff_one,
    ite_eq_right (by decide), PowerSeries.coeff_ofNat_mul, coeff_bPowerSeries_succ,
    coeff_bPS_mul_two]; ring

private lemma coeff_three_one_sub_bPS_sq (R : Type*) [CommRing R] :
    PowerSeries.coeff 3 ((1 - bPowerSeries R 0) ^ 2) =
      2 * bGen R 0 0 * bGen R 0 1 - 2 * bGen R 0 2 := by
  rw [sub_sq, one_pow, mul_one, sq, map_add, map_sub, PowerSeries.coeff_one,
    ite_eq_right (by decide), PowerSeries.coeff_ofNat_mul, coeff_bPowerSeries_succ,
    coeff_bPS_mul_three]; ring

private lemma coeff_genRelPS_succ (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff (n + 1) (genRelPS R) =
      PowerSeries.coeff n (bPowerSeries R 1 * bPowerSeries R 1) +
        2 * (PowerSeries.coeff n (bPowerSeries R 2) -
          PowerSeries.coeff n (bPowerSeries R 2 * bPowerSeries R 0)) +
        4 * (PowerSeries.coeff (n + 1) ((1 - bPowerSeries R 0) ^ 2) +
          2 * bGen R 0 0 * PowerSeries.coeff n ((1 - bPowerSeries R 0) ^ 2)) := by
  have h : genRelPS R =
      PowerSeries.X * (bPowerSeries R 1 * bPowerSeries R 1) +
        PowerSeries.X * (2 * (bPowerSeries R 2 - bPowerSeries R 2 * bPowerSeries R 0)) +
        4 * ((1 - bPowerSeries R 0) ^ 2 +
          PowerSeries.C (2 * bGen R 0 0) * (PowerSeries.X * (1 - bPowerSeries R 0) ^ 2)) := by
    rw [genRelPS, map_mul, map_ofNat]
    ring
  rw [h, map_add, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_ofNat_mul, map_sub, PowerSeries.coeff_ofNat_mul, map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]

/-- The `-1`-st Laurent coefficient of `genRelRHS R` is `4`. -/
theorem coeff_genRelRHS_neg_one (R : Type*) [CommRing R] :
    (genRelRHS R).coeff (-1) = 4 := by
  rw [coeff_genRelRHS_eq, neg_add_cancel]
  change (HahnSeries.ofPowerSeries ℤ (CoordPoly R) (genRelPS R)).coeff (0 : ℕ) = 4
  rw [coeff_ofPowerSeries_nat, show genRelPS R = PowerSeries.X * ((bPowerSeries R 1) ^ 2 +
      2 * bPowerSeries R 2 * (1 - bPowerSeries R 0) +
      8 * PowerSeries.C (bGen R 0 0) * (1 - bPowerSeries R 0) ^ 2) +
      4 * (1 - bPowerSeries R 0) ^ 2 from by rw [genRelPS]; ring,
    map_add, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_ofNat_mul, coeff_zero_one_sub_bPS_sq]
  ring

/-- The `0`-th Laurent coefficient of `genRelRHS R` is `0`. -/
theorem coeff_genRelRHS_zero (R : Type*) [CommRing R] :
    (genRelRHS R).coeff 0 = 0 := by
  rw [coeff_genRelRHS_eq, zero_add]
  change (HahnSeries.ofPowerSeries ℤ (CoordPoly R) (genRelPS R)).coeff (1 : ℕ) = 0
  rw [coeff_ofPowerSeries_nat, coeff_genRelPS_succ R 0, coeff_bPS_mul_zero,
    coeff_bPowerSeries_zero, coeff_bPS_mul_zero, coeff_one_one_sub_bPS_sq,
    coeff_zero_one_sub_bPS_sq]; ring

private lemma coeff_genRelRHS_one (R : Type*) [CommRing R] :
    (genRelRHS R).coeff 1 =
      2 * bGen R 2 0 - 12 * (bGen R 0 0) ^ 2 - 8 * bGen R 0 1 := by
  rw [coeff_genRelRHS_eq]
  change (HahnSeries.ofPowerSeries ℤ (CoordPoly R) (genRelPS R)).coeff (2 : ℕ) = _
  rw [coeff_ofPowerSeries_nat, coeff_genRelPS_succ R 1, coeff_bPS_mul_one,
    coeff_bPowerSeries_succ, coeff_bPS_mul_one, coeff_two_one_sub_bPS_sq,
    coeff_one_one_sub_bPS_sq]; ring

private lemma coeff_genRelRHS_two (R : Type*) [CommRing R] :
    (genRelRHS R).coeff 2 =
      (bGen R 1 0) ^ 2 + 2 * bGen R 2 1 - 2 * (bGen R 0 0 * bGen R 2 0) +
        8 * (bGen R 0 0) ^ 3 - 8 * (bGen R 0 0 * bGen R 0 1) - 8 * bGen R 0 2 := by
  rw [coeff_genRelRHS_eq]
  change (HahnSeries.ofPowerSeries ℤ (CoordPoly R) (genRelPS R)).coeff (3 : ℕ) = _
  rw [coeff_ofPowerSeries_nat, coeff_genRelPS_succ R 2, coeff_bPS_mul_two,
    coeff_bPowerSeries_succ, coeff_bPS_mul_two, coeff_three_one_sub_bPS_sq,
    coeff_two_one_sub_bPS_sq]; ring

/-! ### Invariant polynomials $\lambda_{2j+2}$ and generating series ${\bf m}(\xi)$ -/

/-- The scaled polynomial $4 \lambda_{2j+2}$ in `CoordPoly R` for $j \ge 1$, defined as the
$j$-th Laurent coefficient of `genRelRHS R`. -/
noncomputable def fourLambdaPoly (R : Type*) [CommRing R] (j : ℕ) (hj : 0 < j) : CoordPoly R :=
  (genRelRHS R).coeff ((⟨j, hj⟩ : {n : ℕ // 0 < n}).1 : ℤ)

/-- Unfolding lemma for `fourLambdaPoly`. -/
theorem fourLambdaPoly_def (R : Type*) [CommRing R] (j : ℕ) (hj : 0 < j) :
    fourLambdaPoly R j hj = (genRelRHS R).coeff (j : ℤ) := rfl

/-- The invariant polynomial $\lambda_{2j+2}$ in `CoordPoly R` for $j \ge 1$ over a
$\mathbb{Q}$-algebra `R`. -/
noncomputable def lambdaPoly (R : Type*) [CommRing R] [Algebra ℚ R] (j : ℕ) (hj : 0 < j) :
    CoordPoly R :=
  algebraMap ℚ R (1 / 4) • (genRelRHS R).coeff ((⟨j, hj⟩ : {n : ℕ // 0 < n}).1 : ℤ)

/-- Unfolding lemma for `lambdaPoly`. -/
theorem lambdaPoly_def (R : Type*) [CommRing R] [Algebra ℚ R] (j : ℕ) (hj : 0 < j) :
    lambdaPoly R j hj = algebraMap ℚ R (1 / 4) • (genRelRHS R).coeff (j : ℤ) := rfl

private lemma quarter_smul_four_mul {R : Type*} [CommRing R] [Algebra ℚ R] (p : CoordPoly R) :
    algebraMap ℚ R (1 / 4) • ((4 : CoordPoly R) * p) = p := by
  rw [show (4 : CoordPoly R) = MvPolynomial.C (algebraMap ℚ R 4) by rw [map_ofNat, map_ofNat],
    MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul, ← map_mul,
    show (1 / 4 : ℚ) * 4 = 1 by norm_num, map_one, map_one, one_mul]

/-- Multiplying `lambdaPoly R j hj` by `4` recovers `fourLambdaPoly R j hj`. -/
theorem four_mul_lambdaPoly (R : Type*) [CommRing R] [Algebra ℚ R] (j : ℕ) (hj : 0 < j) :
    4 * lambdaPoly R j hj = fourLambdaPoly R j hj := by
  rw [lambdaPoly_def, fourLambdaPoly_def, MvPolynomial.smul_eq_C_mul,
    show (4 : CoordPoly R) = MvPolynomial.C (algebraMap ℚ R 4) by rw [map_ofNat, map_ofNat],
    ← mul_assoc, ← map_mul, ← map_mul, show (4 : ℚ) * (1 / 4) = 1 by norm_num,
    map_one, map_one, one_mul]

/-- The formal Laurent series $\xi^{-1} + \sum_{j=1}^\infty c_j \xi^j$ associated with any
family `lam : (j : ℕ) → 0 < j → CoordPoly R`. -/
noncomputable def mSeriesOf (R : Type*) [CommRing R]
    (lam : (j : ℕ) → 0 < j → CoordPoly R) : SeriesPoly R :=
  xiInv R + HahnSeries.ofPowerSeries ℤ (CoordPoly R)
    (PowerSeries.mk fun n : ℕ ↦ if hn : 0 < n then lam n hn else 0)

private lemma coeff_mSeriesOf_nonpos (R : Type*) [CommRing R]
    (lam : (j : ℕ) → 0 < j → CoordPoly R) {m : ℤ} (hm : m ≤ 0) :
    (mSeriesOf R lam).coeff m = if m = -1 then 1 else 0 := by
  rw [mSeriesOf, HahnSeries.coeff_add, xiInv_def, HahnSeries.coeff_single]
  rcases lt_or_eq_of_le hm with hm_lt | rfl
  · rw [coeff_ofPowerSeries_of_lt _ (by omega), add_zero]; split_ifs <;> rfl
  · have h0 : (HahnSeries.ofPowerSeries ℤ (CoordPoly R)
        (PowerSeries.mk fun n : ℕ ↦ if hn : 0 < n then lam n hn else 0)).coeff 0 = 0 := by
      change (HahnSeries.ofPowerSeries ℤ (CoordPoly R) _).coeff (0 : ℕ) = 0
      rw [coeff_ofPowerSeries_nat, PowerSeries.coeff_mk, dite_eq_right (lt_irrefl 0)]
    rw [h0, add_zero]; split_ifs <;> rfl

private lemma coeff_mSeriesOf_nat (R : Type*) [CommRing R]
    (lam : (j : ℕ) → 0 < j → CoordPoly R) (j : ℕ) (hj : 0 < j) :
    (mSeriesOf R lam).coeff (j : ℤ) = lam j hj := by
  rw [mSeriesOf, HahnSeries.coeff_add, xiInv_def, HahnSeries.coeff_single_of_ne (by omega),
    zero_add, coeff_ofPowerSeries_nat, PowerSeries.coeff_mk, dite_eq_left hj]

/-- The generating series ${\bf m}(\xi) = \xi^{-1} + \sum_{j=1}^\infty \lambda_{2j+2} \xi^j$
in `SeriesPoly R`. -/
noncomputable def mSeries (R : Type*) [CommRing R] [Algebra ℚ R] : SeriesPoly R :=
  mSeriesOf R (lambdaPoly R)

/-- Unfolding lemma for `mSeries`. -/
theorem mSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    mSeries R = mSeriesOf R (lambdaPoly R) := rfl

/-- Every Laurent coefficient of `mSeries R` at degree strictly below `-1` vanishes. -/
@[simp]
theorem coeff_mSeries_of_lt_neg_one (R : Type*) [CommRing R] [Algebra ℚ R]
    {m : ℤ} (hm : m < -1) : (mSeries R).coeff m = 0 := by
  rw [mSeries_def, coeff_mSeriesOf_nonpos R (lambdaPoly R) (by omega), ite_eq_right (by omega)]

/-- The `-1`-st Laurent coefficient of `mSeries R` is `1`. -/
@[simp]
theorem coeff_mSeries_neg_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    (mSeries R).coeff (-1) = 1 := by
  rw [mSeries_def, coeff_mSeriesOf_nonpos R (lambdaPoly R) (by decide), ite_eq_left rfl]

/-- The `0`-th Laurent coefficient of `mSeries R` is `0`. -/
@[simp]
theorem coeff_mSeries_zero (R : Type*) [CommRing R] [Algebra ℚ R] :
    (mSeries R).coeff 0 = 0 := by
  rw [mSeries_def, coeff_mSeriesOf_nonpos R (lambdaPoly R) (le_refl 0),
    ite_eq_right (by decide)]

/-- For positive `j : ℕ`, the $j$-th Laurent coefficient of `mSeries R` is `lambdaPoly R j hj`. -/
@[simp]
theorem coeff_mSeries_nat (R : Type*) [CommRing R] [Algebra ℚ R] (j : ℕ) (hj : 0 < j) :
    (mSeries R).coeff (j : ℤ) = lambdaPoly R j hj :=
  coeff_mSeriesOf_nat R (lambdaPoly R) j hj

private lemma coeff_two_mul_series (R : Type*) [CommRing R] (f : SeriesPoly R) (m : ℤ) :
    (2 * f).coeff m = 2 * f.coeff m := by
  rw [two_mul, HahnSeries.coeff_add, ← two_mul]

private lemma coeff_four_mul_series (R : Type*) [CommRing R] (f : SeriesPoly R) (m : ℤ) :
    (4 * f).coeff m = 4 * f.coeff m := by
  have h4 : (4 : SeriesPoly R) * f = 2 * (2 * f) := by generalize f = x; ring
  rw [h4, coeff_two_mul_series, coeff_two_mul_series]; ring

/-- The generating function relation $4 {\bf m}(\xi) = {\bf b}_2(\xi)^2 +
2 {\bf b}_3(\xi)(1 - {\bf b}_1(\xi)) + 4(\xi^{-1} + 2 b_{1,1})(1 - {\bf b}_1(\xi))^2$. -/
theorem four_mul_mSeries_eq (R : Type*) [CommRing R] [Algebra ℚ R] :
    4 * mSeries R = genRelRHS R := by
  rw [HahnSeries.ext_iff, funext_iff]; intro m; rw [coeff_four_mul_series]
  rcases lt_trichotomy m (-1) with hm | rfl | hm
  · rw [coeff_mSeries_of_lt_neg_one R hm, mul_zero, coeff_genRelRHS_of_lt_neg_one R hm]
  · rw [coeff_mSeries_neg_one, mul_one, coeff_genRelRHS_neg_one]
  · rcases lt_trichotomy m 0 with hm0 | rfl | hm0
    · omega
    · rw [coeff_mSeries_zero, mul_zero, coeff_genRelRHS_zero]
    · obtain ⟨j, hj_eq⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hm0)
      have hj : 0 < j := by omega
      subst hj_eq; rw [coeff_mSeries_nat R j hj, four_mul_lambdaPoly, fourLambdaPoly_def]

/-- Uniqueness of the polynomial coefficients `lambdaPoly R` satisfying the generating relation. -/
theorem lambdaPoly_unique (R : Type*) [CommRing R] [Algebra ℚ R]
    (lam : (j : ℕ) → 0 < j → CoordPoly R)
    (hlam : 4 * mSeriesOf R lam = genRelRHS R) :
    lam = lambdaPoly R := by
  funext j hj
  have hcoeff := congrArg (fun f : SeriesPoly R ↦ f.coeff (j : ℤ)) hlam
  rw [coeff_four_mul_series, coeff_mSeriesOf_nat R lam j hj] at hcoeff
  rw [lambdaPoly_def, ← hcoeff, quarter_smul_four_mul]

/-- Pointwise uniqueness of the polynomial coefficients `lambdaPoly R`. -/
theorem lambdaPoly_unique_apply (R : Type*) [CommRing R] [Algebra ℚ R]
    (lam : (j : ℕ) → 0 < j → CoordPoly R)
    (hlam : 4 * mSeriesOf R lam = genRelRHS R) (j : ℕ) (hj : 0 < j) :
    lam j hj = lambdaPoly R j hj :=
  congr_fun (congr_fun (lambdaPoly_unique R lam hlam) j) hj

private lemma series_eq_zero_of_four_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    {g : SeriesPoly R} (hg : 4 * g = 0) : g = 0 := by
  have h4 : (4 : SeriesPoly R) = HahnSeries.C (MvPolynomial.C (algebraMap ℚ R 4)) := by
    rw [map_ofNat, map_ofNat, map_ofNat]
  have hinv : HahnSeries.C (MvPolynomial.C (algebraMap ℚ R (1 / 4))) * (4 : SeriesPoly R) = 1 := by
    rw [h4, ← map_mul, ← map_mul, ← map_mul]
    have hq : (1 / 4 : ℚ) * 4 = 1 := by norm_num
    rw [hq, map_one, map_one, map_one]
  calc
    g = 1 * g := (one_mul g).symm
    _ = HahnSeries.C (MvPolynomial.C (algebraMap ℚ R (1 / 4))) * ((4 : SeriesPoly R) * g) := by
          rw [← mul_assoc, hinv]
    _ = 0 := by rw [hg, mul_zero]

/-- Uniqueness of the generating Laurent series `mSeries R`. -/
theorem mSeries_eq_of_four_mul_eq (R : Type*) [CommRing R] [Algebra ℚ R]
    {f : SeriesPoly R} (hf : 4 * f = genRelRHS R) :
    f = mSeries R := by
  refine sub_eq_zero.mp (series_eq_zero_of_four_mul ?_)
  rw [mul_sub, hf, four_mul_mSeries_eq, sub_self]

/-! ### Lifted derivations and action of $\mathcal{D}_1$ -/

/-- Coefficientwise lift of $\mathcal{D}_1$ to `SeriesPoly R`. -/
noncomputable def seriesDerivOne (R : Type*) [CommRing R] :
    Derivation R (SeriesPoly R) (SeriesPoly R) :=
  LaurentSeries.coeffDerivation (derivOne R)

/-- Coefficientwise lift of $\mathcal{D}_{2r+1}$ to `SeriesPoly R`. -/
noncomputable def seriesDerivMode (R : Type*) [CommRing R] (r : ℕ) :
    Derivation R (SeriesPoly R) (SeriesPoly R) :=
  LaurentSeries.coeffDerivation (derivMode R r)

/-- Coefficientwise lift of $\mathcal{D}_k$ (for odd $k$) to `SeriesPoly R`. -/
noncomputable def seriesDerivOp (R : Type*) [CommRing R] (k : ℕ) (hk : Odd k) :
    Derivation R (SeriesPoly R) (SeriesPoly R) :=
  LaurentSeries.coeffDerivation (derivOp R k hk)

/-- Coefficient formula for `seriesDerivOne`. -/
@[simp]
theorem coeff_seriesDerivOne (R : Type*) [CommRing R] (f : SeriesPoly R) (m : ℤ) :
    (seriesDerivOne R f).coeff m = derivOne R (f.coeff m) :=
  LaurentSeries.coeff_coeffDerivation (derivOne R) f m

/-- Coefficient formula for `seriesDerivMode`. -/
@[simp]
theorem coeff_seriesDerivMode (R : Type*) [CommRing R] (r : ℕ) (f : SeriesPoly R) (m : ℤ) :
    (seriesDerivMode R r f).coeff m = derivMode R r (f.coeff m) :=
  LaurentSeries.coeff_coeffDerivation (derivMode R r) f m

/-- Coefficient formula for `seriesDerivOp`. -/
@[simp]
theorem coeff_seriesDerivOp (R : Type*) [CommRing R] (k : ℕ) (hk : Odd k)
    (f : SeriesPoly R) (m : ℤ) :
    (seriesDerivOp R k hk f).coeff m = derivOp R k hk (f.coeff m) :=
  LaurentSeries.coeff_coeffDerivation (derivOp R k hk) f m

/-- Unfolding `seriesDerivOp` in terms of `seriesDerivMode`. -/
theorem seriesDerivOp_def (R : Type*) [CommRing R] (k : ℕ) (hk : Odd k) :
    seriesDerivOp R k hk = seriesDerivMode R ((k - 1) / 2) := by
  rw [seriesDerivOp, derivOp_def, seriesDerivMode]

/-- Mode-zero series derivation coincides with `seriesDerivOne`. -/
theorem seriesDerivMode_zero (R : Type*) [CommRing R] :
    seriesDerivMode R 0 = seriesDerivOne R := by
  rw [seriesDerivMode, derivMode_zero, seriesDerivOne]

/-- Odd-index `1` series derivation coincides with `seriesDerivOne`. -/
theorem seriesDerivOp_one (R : Type*) [CommRing R] :
    seriesDerivOp R 1 odd_one = seriesDerivOne R := by
  rw [seriesDerivOp, derivOp_one, seriesDerivOne]

private lemma single_zero_eq {A : Type*} [Zero A] (m : ℤ) :
    (HahnSeries.single m (0 : A) : HahnSeries ℤ A) = 0 := by
  rw [HahnSeries.ext_iff, funext_iff]; intro n; simp

private lemma single_four_mul {R : Type*} [CommRing R] (m : ℤ) (a : CoordPoly R) :
    HahnSeries.single m (4 * a) = 4 * HahnSeries.single m a := by
  rw [HahnSeries.ext_iff, funext_iff]; intro n
  rw [coeff_four_mul_series, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

private lemma seriesDeriv_two {R : Type*} [CommRing R]
    (D : Derivation R (SeriesPoly R) (SeriesPoly R)) : D 2 = 0 := by
  rw [show (2 : SeriesPoly R) = 1 + 1 from one_add_one_eq_two.symm,
    map_add, D.map_one_eq_zero, add_zero]

private lemma seriesDeriv_four {R : Type*} [CommRing R]
    (D : Derivation R (SeriesPoly R) (SeriesPoly R)) : D 4 = 0 := by
  rw [show (4 : SeriesPoly R) = 2 + 2 by norm_num, map_add, seriesDeriv_two, add_zero]

private lemma seriesDeriv_two_mul {R : Type*} [CommRing R]
    (D : Derivation R (SeriesPoly R) (SeriesPoly R)) (x : SeriesPoly R) : D (2 * x) = 2 * D x := by
  rw [two_mul, map_add, ← two_mul]

private lemma seriesDeriv_four_mul {R : Type*} [CommRing R]
    (D : Derivation R (SeriesPoly R) (SeriesPoly R)) (x : SeriesPoly R) : D (4 * x) = 4 * D x := by
  have h4 : (4 : SeriesPoly R) * x = 2 * (2 * x) := by generalize x = y; ring
  have h4' : (4 : SeriesPoly R) * D x = 2 * (2 * D x) := by generalize D x = y; ring
  rw [h4, seriesDeriv_two_mul, seriesDeriv_two_mul, h4']

private lemma seriesDeriv_sq {R : Type*} [CommRing R]
    (D : Derivation R (SeriesPoly R) (SeriesPoly R)) (x : SeriesPoly R) :
    D (x ^ 2) = 2 * x * D x := by rw [sq, Derivation.leibniz, smul_eq_mul, ← two_mul, mul_assoc]

private lemma seriesDerivOne_xiInv (R : Type*) [CommRing R] :
    seriesDerivOne R (xiInv R) = 0 := by
  rw [seriesDerivOne, xiInv_def, LaurentSeries.coeffDerivation_single,
    Derivation.map_one_eq_zero, single_zero_eq]

private lemma seriesDerivOne_xiInv_pow (R : Type*) [CommRing R] (r : ℕ) :
    seriesDerivOne R (xiInv R ^ r) = 0 := by
  induction r with
  | zero => rw [pow_zero, Derivation.map_one_eq_zero]
  | succ r ih => rw [pow_succ, Derivation.leibniz, smul_eq_mul, ih, seriesDerivOne_xiInv]; simp

private lemma seriesDerivMode_xiInv (R : Type*) [CommRing R] (r : ℕ) :
    seriesDerivMode R r (xiInv R) = 0 := by
  rw [seriesDerivMode, xiInv_def, LaurentSeries.coeffDerivation_single,
    Derivation.map_one_eq_zero, single_zero_eq]

private lemma seriesDerivOne_bSeries_of {R : Type*} [CommRing R] (a b : Fin 3)
    (h : ∀ j : ℕ, derivOne R (bGen R a j) = bGen R b j) :
    seriesDerivOne R (bSeries R a) = bSeries R b := by
  rw [HahnSeries.ext_iff, funext_iff]; intro m; rw [coeff_seriesDerivOne]
  rcases le_or_gt m 0 with hm | hm
  · rw [coeff_bSeries_of_nonpos R a hm, coeff_bSeries_of_nonpos R b hm, map_zero]
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hm)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hm1 : m = (j + 1 : ℤ) := by rw [hn]; push_cast; rfl
    rw [hm1, coeff_bSeries_succ, coeff_bSeries_succ, h j]

/-- Action of $\mathcal{D}_1$ on ${\bf b}_1(\xi)$:
$\mathcal{D}_1({\bf b}_1(\xi)) = {\bf b}_2(\xi)$. -/
theorem seriesDerivOne_bSeries_zero (R : Type*) [CommRing R] :
    seriesDerivOne R (bSeries R 0) = bSeries R 1 :=
  seriesDerivOne_bSeries_of 0 1 (derivOne_bGen_zero R)

/-- Action of $\mathcal{D}_1$ on ${\bf b}_2(\xi)$:
$\mathcal{D}_1({\bf b}_2(\xi)) = {\bf b}_3(\xi)$. -/
theorem seriesDerivOne_bSeries_one (R : Type*) [CommRing R] :
    seriesDerivOne R (bSeries R 1) = bSeries R 2 :=
  seriesDerivOne_bSeries_of 1 2 (derivOne_bGen_one R)

/-- Action of $\mathcal{D}_1$ on ${\bf b}_3(\xi)$:
$\mathcal{D}_1({\bf b}_3(\xi)) = 4 (2 b_{1,1} {\bf b}_2(\xi) + b_{2,1} {\bf b}_1(\xi) +
\xi^{-1} {\bf b}_2(\xi) - b_{2,1})$. -/
theorem seriesDerivOne_bSeries_two (R : Type*) [CommRing R] :
    seriesDerivOne R (bSeries R 2) =
      4 * (2 * HahnSeries.C (bGen R 0 0) * bSeries R 1 +
        HahnSeries.C (bGen R 1 0) * bSeries R 0 +
        xiInv R * bSeries R 1 - HahnSeries.C (bGen R 1 0)) := by
  rw [HahnSeries.ext_iff, funext_iff]; intro m
  rw [coeff_seriesDerivOne, coeff_four_mul_series]
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_sub, mul_assoc, coeff_two_mul_series,
    HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, coeff_xiInv_mul, HahnSeries.coeff_single]
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [coeff_bSeries_of_nonpos R 2 (le_of_lt hm), map_zero,
      coeff_bSeries_of_nonpos R 1 (le_of_lt hm), coeff_bSeries_of_nonpos R 0 (le_of_lt hm),
      coeff_bSeries_of_nonpos R 1 (by omega), ite_eq_right (by omega)]
    ring
  · have h01 : (bSeries R 1).coeff 1 = bGen R 1 0 := coeff_bSeries_succ R 1 0
    rw [coeff_bSeries_of_nonpos R 2 (le_refl 0), map_zero,
      coeff_bSeries_of_nonpos R 1 (le_refl 0), coeff_bSeries_of_nonpos R 0 (le_refl 0),
      zero_add, h01, ite_eq_left rfl]
    ring
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hm)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hm1 : m = (j + 1 : ℤ) := by rw [hn]; push_cast; rfl
    have hm2 : (j : ℤ) + 1 + 1 = ((j + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [hm1, coeff_bSeries_succ R 2 j, derivOne_bGen_two, coeff_bSeries_succ R 1 j,
      coeff_bSeries_succ R 0 j, hm2, coeff_bSeries_succ R 1 (j + 1), ite_eq_right (by omega)]
    ring

private lemma seriesDerivOne_genRelRHS_alg {A : Type*} [CommRing A]
    (B0 B1 B2 XI b11 b21 : A) :
    let dB2 := 4 * (2 * b11 * B1 + b21 * B0 + XI * B1 - b21)
    2 * B1 * B2 + (2 * B2 * (0 - B1) + (1 - B0) * (2 * dB2)) +
      (4 * (XI + 2 * b11) * (2 * (1 - B0) * (0 - B1)) + (1 - B0) ^ 2 * (4 * (2 * b21))) = 0 := by
  intro dB2; ring

/-- The derivation $\mathcal{D}_1$ annihilates `genRelRHS R`. -/
theorem seriesDerivOne_genRelRHS (R : Type*) [CommRing R] :
    seriesDerivOne R (genRelRHS R) = 0 := by
  rw [genRelRHS_def]
  simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, seriesDeriv_sq,
    Derivation.map_one_eq_zero, seriesDeriv_two, seriesDeriv_four, seriesDerivOne_xiInv,
    seriesDerivOne_bSeries_zero, seriesDerivOne_bSeries_one, seriesDerivOne_bSeries_two]
  have hb11 : seriesDerivOne R (HahnSeries.C (bGen R 0 0)) = HahnSeries.C (bGen R 1 0) := by
    rw [HahnSeries.C_apply, seriesDerivOne, LaurentSeries.coeffDerivation_single,
      derivOne_bGen_zero, ← HahnSeries.C_apply]
  rw [hb11]
  simp only [mul_zero, add_zero, zero_add]
  rw [seriesDerivOne_genRelRHS_alg (bSeries R 0) (bSeries R 1) (bSeries R 2) (xiInv R)
    (HahnSeries.C (bGen R 0 0)) (HahnSeries.C (bGen R 1 0))]

/-- The derivation $\mathcal{D}_1$ annihilates the generating series ${\bf m}(\xi)$. -/
theorem seriesDerivOne_mSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    seriesDerivOne R (mSeries R) = 0 := by
  refine series_eq_zero_of_four_mul ?_
  rw [← seriesDeriv_four_mul, four_mul_mSeries_eq, seriesDerivOne_genRelRHS]

/-! ### Action of $\mathcal{D}_{2r+1}$ and annihilation of generating functions -/

/-- The finite Laurent polynomial $\sum_{t=0}^{r-1} b_{i+1, 2t+1} \xi^{t + 1 - r}$ appearing
in the action of $\mathcal{D}_{2r+1}$ on ${\bf b}_j(\xi)$. -/
noncomputable def modeTailSeries (R : Type*) [CommRing R] (r : ℕ) (i : Fin 3) : SeriesPoly R :=
  ∑ t ∈ Finset.range r, HahnSeries.single ((t : ℤ) + 1 - r) (bGen R i t)

/-- Unfolding lemma for `modeTailSeries`. -/
theorem modeTailSeries_def (R : Type*) [CommRing R] (r : ℕ) (i : Fin 3) :
    modeTailSeries R r i =
      ∑ t ∈ Finset.range r, HahnSeries.single ((t : ℤ) + 1 - r) (bGen R i t) := rfl

private lemma coeff_finset_sum {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → SeriesPoly R) (m : ℤ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, HahnSeries.coeff_add, ih, Finset.sum_insert ha]

private lemma sum_single_modeTail_add (R : Type*) [CommRing R] (r : ℕ)
    (a : CoordPoly R) (i : Fin 3) (g : ℕ → CoordPoly R) :
    (∑ t ∈ Finset.range r, HahnSeries.single ((t : ℤ) + 1 - r) (a * bGen R i t + g t)) =
      HahnSeries.C a * modeTailSeries R r i +
        ∑ t ∈ Finset.range r, HahnSeries.single ((t : ℤ) + 1 - r) (g t) := by
  rw [HahnSeries.ext_iff, funext_iff]; intro m
  rw [coeff_finset_sum, HahnSeries.coeff_add, HahnSeries.C_apply,
    HahnSeries.coeff_single_zero_mul, modeTailSeries_def, coeff_finset_sum, coeff_finset_sum]
  simp only [HahnSeries.coeff_single, Finset.mul_sum, mul_ite, mul_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> ring

private lemma modeTail_linear_combo (R : Type*) [CommRing R] (r : ℕ) :
    (∑ t ∈ Finset.range r, HahnSeries.single ((t : ℤ) + 1 - r)
      (2 * (bGen R 0 0 * bGen R 1 t) + bGen R 1 0 * bGen R 0 t + bGen R 1 (t + 1))) =
    2 * HahnSeries.C (bGen R 0 0) * modeTailSeries R r 1 +
      HahnSeries.C (bGen R 1 0) * modeTailSeries R r 0 +
      ∑ t ∈ Finset.range r, HahnSeries.single ((t : ℤ) + 1 - r) (bGen R 1 (t + 1)) := by
  rw [show (∑ t ∈ Finset.range r, HahnSeries.single ((t : ℤ) + 1 - r)
      (2 * (bGen R 0 0 * bGen R 1 t) + bGen R 1 0 * bGen R 0 t + bGen R 1 (t + 1))) =
      ∑ t ∈ Finset.range r, HahnSeries.single ((t : ℤ) + 1 - r)
        ((2 * bGen R 0 0) * bGen R 1 t + (bGen R 1 0 * bGen R 0 t + bGen R 1 (t + 1))) from
      Finset.sum_congr rfl fun t _ ↦ by ring_nf,
    sum_single_modeTail_add, sum_single_modeTail_add, map_mul, map_ofNat]
  ring

private lemma seriesDerivOne_modeTailSeries_of {R : Type*} [CommRing R] (r : ℕ) (a b : Fin 3)
    (h : ∀ t : ℕ, derivOne R (bGen R a t) = bGen R b t) :
    seriesDerivOne R (modeTailSeries R r a) = modeTailSeries R r b := by
  rw [modeTailSeries_def, modeTailSeries_def, map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [seriesDerivOne, LaurentSeries.coeffDerivation_single, h t]

private lemma seriesDerivOne_modeTailSeries_two (R : Type*) [CommRing R] (r : ℕ) :
    seriesDerivOne R (modeTailSeries R r 2) =
      4 * ∑ t ∈ Finset.range r, HahnSeries.single ((t : ℤ) + 1 - r)
        (2 * (bGen R 0 0 * bGen R 1 t) + bGen R 1 0 * bGen R 0 t + bGen R 1 (t + 1)) := by
  rw [modeTailSeries_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [seriesDerivOne, LaurentSeries.coeffDerivation_single, derivOne_bGen_two, single_four_mul]

private lemma coeff_bSeries_mul_modeTailSeries (R : Type*) [CommRing R]
    (i j : Fin 3) (r : ℕ) (m : ℤ) :
    (bSeries R i * modeTailSeries R r j).coeff m =
      ∑ t ∈ Finset.range r, (bSeries R i).coeff (m + r - 1 - t) * bGen R j t := by
  rw [modeTailSeries_def, Finset.mul_sum, coeff_finset_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [HahnSeries.coeff_mul_single, show m - ((t : ℤ) + 1 - r) = m + r - 1 - t by ring]

private lemma coeff_bSeries_mul_modeTailSeries_nonpos (R : Type*) [CommRing R]
    (i j : Fin 3) (r k : ℕ) :
    (bSeries R i * modeTailSeries R r j).coeff (-(k : ℤ)) =
      ∑ t ∈ Finset.range (r - 1 - k), bGen R i (r - 1 - k - 1 - t) * bGen R j t := by
  rw [coeff_bSeries_mul_modeTailSeries]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun t ht hnot ↦ ?_).symm.trans
    (Finset.sum_congr rfl fun t ht ↦ ?_)
  · rw [Finset.mem_range] at ht hnot; rw [coeff_bSeries_of_nonpos R i (by omega), zero_mul]
  · rw [Finset.mem_range] at ht
    rw [show -(k : ℤ) + r - 1 - t = ((r - 1 - k - 1 - t : ℕ) + 1 : ℤ) by omega, coeff_bSeries_succ]

private lemma coeff_bSeries_mul_modeTailSeries_pos (R : Type*) [CommRing R]
    (i j : Fin 3) (r k : ℕ) :
    (bSeries R i * modeTailSeries R r j).coeff (k + 1 : ℤ) =
      ∑ t ∈ Finset.range r, bGen R i (k + r - 1 - t) * bGen R j t := by
  rw [coeff_bSeries_mul_modeTailSeries]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' : t < r := Finset.mem_range.mp ht
  rw [show (k + 1 : ℤ) + r - 1 - t = ((k + r - 1 - t : ℕ) + 1 : ℤ) by omega, coeff_bSeries_succ]

private lemma sum_range_antisymm_bGen_local (R : Type*) [CommRing R]
    (a b : Fin 3) (M : ℕ) :
    ∑ t ∈ Finset.range M,
      (bGen R a (M - 1 - t) * bGen R b t - bGen R b (M - 1 - t) * bGen R a t) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  refine (Finset.sum_range_reflect (fun t ↦ bGen R a (M - 1 - t) * bGen R b t) M).symm.trans ?_
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' : t < M := Finset.mem_range.mp ht
  rw [show M - 1 - (M - 1 - t) = t by omega, mul_comm]

private lemma coeff_bSeries_xiInv_pow_sub_modeTail_nonpos (R : Type*) [CommRing R]
    (r k : ℕ) :
    (bSeries R 1 * xiInv R ^ r - modeTailSeries R r 1).coeff (-(k : ℤ)) = 0 := by
  rw [HahnSeries.coeff_sub, coeff_mul_xiInv_pow, modeTailSeries_def, coeff_finset_sum]
  rcases le_or_gt r k with hrk | hrk
  · rw [coeff_bSeries_of_nonpos R 1 (by omega),
      Finset.sum_eq_zero fun t _ ↦ HahnSeries.coeff_single_of_ne (by omega), sub_zero]
  · rw [show -(k : ℤ) + r = ((r - 1 - k : ℕ) + 1 : ℤ) by omega, coeff_bSeries_succ,
      Finset.sum_eq_single (r - 1 - k)]
    · rw [show ((r - 1 - k : ℕ) : ℤ) + 1 - r = -(k : ℤ) by omega,
        HahnSeries.coeff_single_same, sub_self]
    · intro t _ ht; exact HahnSeries.coeff_single_of_ne (by omega)
    · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs

/-- Action of $\mathcal{D}_{2r+1}$ on ${\bf b}_1(\xi)$:
$\mathcal{D}_{2r+1}({\bf b}_1(\xi)) = {\bf b}_1(\xi) P_2^{(r)}(\xi) +
{\bf b}_2(\xi) (\xi^{-r} - P_1^{(r)}(\xi)) - P_2^{(r)}(\xi)$. -/
theorem seriesDerivMode_bSeries_zero (R : Type*) [CommRing R] (r : ℕ) :
    seriesDerivMode R r (bSeries R 0) =
      bSeries R 0 * modeTailSeries R r 1 +
        bSeries R 1 * (xiInv R ^ r - modeTailSeries R r 0) - modeTailSeries R r 1 := by
  rw [HahnSeries.ext_iff, funext_iff]; intro m; rw [coeff_seriesDerivMode]
  rcases le_or_gt m 0 with hm | hm
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hm)
    have hm_neg : m = -(k : ℤ) := by omega
    subst hm_neg
    rw [coeff_bSeries_of_nonpos R 0 hm, map_zero, mul_sub]
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_sub]
    have h1 := coeff_bSeries_mul_modeTailSeries_nonpos R 0 1 r k
    have h2 := coeff_bSeries_mul_modeTailSeries_nonpos R 1 0 r k
    have h3 := coeff_bSeries_xiInv_pow_sub_modeTail_nonpos R r k
    rw [HahnSeries.coeff_sub] at h3
    have h4 := sum_range_antisymm_bGen_local R 0 1 (r - 1 - k)
    rw [Finset.sum_sub_distrib, sub_eq_zero, ← h1, ← h2] at h4
    rw [h4, sub_eq_zero.mp h3]
    abel
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hm)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hm1 : m = (j + 1 : ℤ) := by rw [hn]; push_cast; rfl
    rw [hm1, coeff_bSeries_succ, derivMode_bGen_zero]
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_sub, mul_sub]
    rw [coeff_bSeries_mul_modeTailSeries_pos, coeff_bSeries_mul_modeTailSeries_pos,
      coeff_mul_xiInv_pow, show (j + 1 : ℤ) + r = ((j + r : ℕ) + 1 : ℤ) by omega,
      coeff_bSeries_succ, modeTailSeries_def, coeff_finset_sum, Finset.sum_eq_zero fun t ht ↦
        HahnSeries.coeff_single_of_ne (by have := Finset.mem_range.mp ht; omega),
      sub_zero, Finset.sum_sub_distrib]
    simp_rw [mul_comm (bGen R 1 _) (bGen R 0 _)]
    abel

private lemma seriesDerivMode_eq_seriesDerivOne_of {R : Type*} [CommRing R]
    (r : ℕ) (a b : Fin 3)
    (h : ∀ j : ℕ, derivMode R r (bGen R a j) = derivOne R (derivMode R r (bGen R b j))) :
    seriesDerivMode R r (bSeries R a) = seriesDerivOne R (seriesDerivMode R r (bSeries R b)) := by
  rw [HahnSeries.ext_iff, funext_iff]; intro m
  rw [coeff_seriesDerivMode, coeff_seriesDerivOne, coeff_seriesDerivMode]
  rcases le_or_gt m 0 with hm | hm
  · rw [coeff_bSeries_of_nonpos R a hm, coeff_bSeries_of_nonpos R b hm, map_zero, map_zero]
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hm)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hm1 : m = (j + 1 : ℤ) := by rw [hn]; push_cast; rfl
    rw [hm1, coeff_bSeries_succ, coeff_bSeries_succ, h j]

/-- Recursive relation $\mathcal{D}_{2r+1}({\bf b}_2(\xi)) =
\mathcal{D}_1(\mathcal{D}_{2r+1}({\bf b}_1(\xi)))$. -/
theorem seriesDerivMode_bSeries_one_eq_derivOne (R : Type*) [CommRing R] (r : ℕ) :
    seriesDerivMode R r (bSeries R 1) = seriesDerivOne R (seriesDerivMode R r (bSeries R 0)) :=
  seriesDerivMode_eq_seriesDerivOne_of r 1 0 (derivMode_bGen_one_eq_derivOne R r)

/-- Recursive relation $\mathcal{D}_{2r+1}({\bf b}_3(\xi)) =
\mathcal{D}_1(\mathcal{D}_{2r+1}({\bf b}_2(\xi)))$. -/
theorem seriesDerivMode_bSeries_two_eq_derivOne (R : Type*) [CommRing R] (r : ℕ) :
    seriesDerivMode R r (bSeries R 2) = seriesDerivOne R (seriesDerivMode R r (bSeries R 1)) :=
  seriesDerivMode_eq_seriesDerivOne_of r 2 1 (derivMode_bGen_two_eq_derivOne R r)

/-- Action of $\mathcal{D}_{2r+1}$ on ${\bf b}_2(\xi)$:
$\mathcal{D}_{2r+1}({\bf b}_2(\xi)) = {\bf b}_1(\xi) P_3^{(r)}(\xi) +
{\bf b}_3(\xi) (\xi^{-r} - P_1^{(r)}(\xi)) - P_3^{(r)}(\xi)$. -/
theorem seriesDerivMode_bSeries_one (R : Type*) [CommRing R] (r : ℕ) :
    seriesDerivMode R r (bSeries R 1) =
      bSeries R 0 * modeTailSeries R r 2 +
        bSeries R 2 * (xiInv R ^ r - modeTailSeries R r 0) - modeTailSeries R r 2 := by
  rw [seriesDerivMode_bSeries_one_eq_derivOne, seriesDerivMode_bSeries_zero]
  simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul,
    seriesDerivOne_bSeries_zero, seriesDerivOne_bSeries_one, seriesDerivOne_xiInv_pow,
    seriesDerivOne_modeTailSeries_of r 0 1 (derivOne_bGen_zero R),
    seriesDerivOne_modeTailSeries_of r 1 2 (derivOne_bGen_one R)]
  ring

private lemma seriesDerivMode_bSeries_two_compact (R : Type*) [CommRing R] (r : ℕ) :
    seriesDerivMode R r (bSeries R 2) =
      seriesDerivOne R (bSeries R 2) * (xiInv R ^ r - modeTailSeries R r 0) +
        bSeries R 0 * seriesDerivOne R (modeTailSeries R r 2) +
        bSeries R 1 * modeTailSeries R r 2 -
        bSeries R 2 * modeTailSeries R r 1 -
        seriesDerivOne R (modeTailSeries R r 2) := by
  rw [seriesDerivMode_bSeries_two_eq_derivOne, seriesDerivMode_bSeries_one]
  simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul,
    seriesDerivOne_bSeries_zero, seriesDerivOne_xiInv_pow,
    seriesDerivOne_modeTailSeries_of r 0 1 (derivOne_bGen_zero R)]
  ring

private lemma seriesDerivMode_bSeries_two_alg {A : Type*} [CommRing A]
    (B0 B1 B2 XI XIr b11 b21 P0 P1 P2 S : A) :
    4 * (2 * b11 * B1 + b21 * B0 + XI * B1 - b21) * (XIr - P0) +
      B0 * (4 * (2 * b11 * P1 + b21 * P0 + S)) + B1 * P2 - B2 * P1 -
      4 * (2 * b11 * P1 + b21 * P0 + S) =
    4 * (B1 * (2 * b11 + XI) - b21) * (XIr - P0) +
      4 * B0 * (b21 * XIr + (2 * b11 * P1 + S)) + B1 * P2 - B2 * P1 -
      4 * (2 * b11 * P1 + b21 * P0 + S) := by ring

/-- Action of $\mathcal{D}_{2r+1}$ on ${\bf b}_3(\xi)$. -/
theorem seriesDerivMode_bSeries_two (R : Type*) [CommRing R] (r : ℕ) :
    seriesDerivMode R r (bSeries R 2) =
      4 * (bSeries R 1 * (2 * HahnSeries.C (bGen R 0 0) + xiInv R) - HahnSeries.C (bGen R 1 0)) *
          (xiInv R ^ r - modeTailSeries R r 0) +
        4 * bSeries R 0 *
          (HahnSeries.C (bGen R 1 0) * xiInv R ^ r +
            ∑ t ∈ Finset.range r, HahnSeries.single ((t : ℤ) + 1 - r)
              (2 * (bGen R 0 0 * bGen R 1 t) + bGen R 1 (t + 1))) +
        bSeries R 1 * modeTailSeries R r 2 -
        bSeries R 2 * modeTailSeries R r 1 -
        4 * ∑ t ∈ Finset.range r, HahnSeries.single ((t : ℤ) + 1 - r)
          (2 * (bGen R 0 0 * bGen R 1 t) + bGen R 1 0 * bGen R 0 t + bGen R 1 (t + 1)) := by
  rw [seriesDerivMode_bSeries_two_compact, seriesDerivOne_bSeries_two,
    seriesDerivOne_modeTailSeries_two, modeTail_linear_combo,
    show (∑ t ∈ Finset.range r, HahnSeries.single ((t : ℤ) + 1 - r)
        (2 * (bGen R 0 0 * bGen R 1 t) + bGen R 1 (t + 1))) =
        ∑ t ∈ Finset.range r, HahnSeries.single ((t : ℤ) + 1 - r)
          ((2 * bGen R 0 0) * bGen R 1 t + bGen R 1 (t + 1)) from
      Finset.sum_congr rfl fun t _ ↦ by ring_nf,
    sum_single_modeTail_add, map_mul, map_ofNat]
  rw [seriesDerivMode_bSeries_two_alg (bSeries R 0) (bSeries R 1) (bSeries R 2) (xiInv R)
    (xiInv R ^ r) (HahnSeries.C (bGen R 0 0)) (HahnSeries.C (bGen R 1 0))
    (modeTailSeries R r 0) (modeTailSeries R r 1) (modeTailSeries R r 2)
    (∑ t ∈ Finset.range r, HahnSeries.single ((t : ℤ) + 1 - r) (bGen R 1 (t + 1)))]

private lemma seriesDerivMode_genRelRHS_telescoping (R : Type*) [CommRing R] (r : ℕ) :
    xiInv R * modeTailSeries R r 1 -
      ∑ t ∈ Finset.range r, HahnSeries.single ((t : ℤ) + 1 - r) (bGen R 1 (t + 1)) -
      HahnSeries.C (bGen R 1 0) * xiInv R ^ r +
      HahnSeries.C (bGen R 1 r) = 0 := by
  let f : ℕ → SeriesPoly R := fun t ↦ HahnSeries.single ((t : ℤ) - r) (bGen R 1 t)
  have h1 : xiInv R * modeTailSeries R r 1 = ∑ t ∈ Finset.range r, f t := by
    rw [modeTailSeries_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [xiInv_def, HahnSeries.single_mul_single, one_mul,
        show (-1 : ℤ) + ((t : ℤ) + 1 - r) = (t : ℤ) - r by ring]
  have h2 : (∑ t ∈ Finset.range r, HahnSeries.single ((t : ℤ) + 1 - r) (bGen R 1 (t + 1))) =
      ∑ t ∈ Finset.range r, f (t + 1) := Finset.sum_congr rfl fun t _ ↦ rfl
  have h3 : HahnSeries.C (bGen R 1 0) * xiInv R ^ r = f 0 := by
    rw [xiInv_pow, HahnSeries.C_apply, HahnSeries.single_mul_single, mul_one, zero_add]
    dsimp [f]; rw [zero_sub]
  have h4 : HahnSeries.C (bGen R 1 r) = f r := by
    rw [HahnSeries.C_apply]; dsimp [f]; rw [sub_self]
  rw [h1, h2, h3, h4, ← Finset.sum_sub_distrib, Finset.sum_range_sub' f r]; abel

private lemma genRelRHS_deriv_alg {A : Type*} [CommRing A]
    (B0 B1 B2 XI XIr b11 b21 b2r P0 P1 P2 S : A) :
    let DB0 := B0 * P1 + B1 * (XIr - P0) - P1
    let DB1 := B0 * P2 + B2 * (XIr - P0) - P2
    let dB2 := 4 * (2 * b11 * B1 + b21 * B0 + XI * B1 - b21)
    let dP2 := 4 * (2 * b11 * P1 + b21 * P0 + S)
    let DB2 := dB2 * (XIr - P0) + B0 * dP2 + B1 * P2 - B2 * P1 - dP2
    2 * B1 * DB1 + (2 * B2 * (0 - DB0) + (1 - B0) * (2 * DB2)) +
      (4 * (XI + 2 * b11) * (2 * (1 - B0) * (0 - DB0)) + (1 - B0) ^ 2 * (4 * (2 * b2r))) =
      8 * (1 - B0) ^ 2 * (XI * P1 - S - b21 * XIr + b2r) := by
  intro DB0 DB1 dB2 dP2 DB2; ring

/-- Every mode derivation $\mathcal{D}_{2r+1}$ annihilates `genRelRHS R`. -/
theorem seriesDerivMode_genRelRHS (R : Type*) [CommRing R] (r : ℕ) :
    seriesDerivMode R r (genRelRHS R) = 0 := by
  rw [genRelRHS_def]
  simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, seriesDeriv_sq,
    Derivation.map_one_eq_zero, seriesDeriv_two, seriesDeriv_four, seriesDerivMode_xiInv,
    show seriesDerivMode R r (HahnSeries.C (bGen R 0 0)) = HahnSeries.C (bGen R 1 r) by
      rw [HahnSeries.C_apply, seriesDerivMode, LaurentSeries.coeffDerivation_single,
        derivMode_bGen_zero_zero, ← HahnSeries.C_apply],
    seriesDerivMode_bSeries_one, seriesDerivMode_bSeries_zero,
    seriesDerivMode_bSeries_two_compact, seriesDerivOne_bSeries_two,
    seriesDerivOne_modeTailSeries_two, modeTail_linear_combo, mul_zero, add_zero, zero_add]
  rw [genRelRHS_deriv_alg (bSeries R 0) (bSeries R 1) (bSeries R 2) (xiInv R) (xiInv R ^ r)
    (HahnSeries.C (bGen R 0 0)) (HahnSeries.C (bGen R 1 0)) (HahnSeries.C (bGen R 1 r))
    (modeTailSeries R r 0) (modeTailSeries R r 1) (modeTailSeries R r 2)
    (∑ t ∈ Finset.range r, HahnSeries.single ((t : ℤ) + 1 - r) (bGen R 1 (t + 1))),
    seriesDerivMode_genRelRHS_telescoping, mul_zero]

/-- Every mode derivation $\mathcal{D}_{2r+1}$ annihilates the generating series ${\bf m}(\xi)$. -/
theorem seriesDerivMode_mSeries (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) :
    seriesDerivMode R r (mSeries R) = 0 := by
  refine series_eq_zero_of_four_mul ?_
  rw [← seriesDeriv_four_mul, four_mul_mSeries_eq, seriesDerivMode_genRelRHS]

/-- Every odd-indexed derivation $\mathcal{D}_k$ annihilates ${\bf m}(\xi)$. -/
theorem seriesDerivOp_mSeries (R : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ) (hk : Odd k) :
    seriesDerivOp R k hk (mSeries R) = 0 := by
  rw [seriesDerivOp_def]; exact seriesDerivMode_mSeries R ((k - 1) / 2)

/-! ### Invariance theorem and directional derivatives -/

/-- Every odd-indexed derivation $\mathcal{D}_k$ annihilates `fourLambdaPoly R j hj` over any
commutative ring `R`. -/
theorem invthm_fourLambda (R : Type*) [CommRing R] (k : ℕ) (hk : Odd k)
    (j : ℕ) (hj : 0 < j) :
    derivOp R k hk (fourLambdaPoly R j hj) = 0 := by
  rw [derivOp_def, fourLambdaPoly_def, ← coeff_seriesDerivMode, seriesDerivMode_genRelRHS,
    HahnSeries.coeff_zero]

/-- For every odd natural number $k$ and $j \ge 1$, the derivation $\mathcal{D}_k$ annihilates
the polynomial $\lambda_{2j+2}$ in `CoordPoly R`. -/
theorem invthm (R : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ) (hk : Odd k)
    (j : ℕ) (hj : 0 < j) :
    derivOp R k hk (lambdaPoly R j hj) = 0 := by
  have h := congrArg (fun f : SeriesPoly R ↦ f.coeff (j : ℤ)) (seriesDerivOp_mSeries R k hk)
  simpa [coeff_mSeries_nat R j hj] using h

/-- Complex specialization of the invariant theorem: $\mathcal{D}_k(\lambda_{2j+2}) = 0$ in
`CoordPoly ℂ` for every odd $k$ and $j \ge 1$. -/
theorem invthm_complex (k : ℕ) (hk : Odd k) (j : ℕ) (hj : 0 < j) :
    derivOp ℂ k hk (lambdaPoly ℂ j hj) = 0 :=
  invthm ℂ k hk j hj

/-- Stage preservation for `derivOp ℂ k hk` evaluated on finite-stage points `x : C3 g`. -/
theorem evalC3_derivOp_X_eq_zero_of_ge (k : ℕ) (hk : Odd k) (g : ℕ) (x : C3 g)
    (i : Fin 3) (m : ℕ) (hm : g ≤ m) :
    evalC3 g (derivOp ℂ k hk (MvPolynomial.X (i, m))) x = 0 := by
  rw [evalC3_apply, evalCInf_apply, ← bGen_def]
  refine eval_derivOp_bGen_eq_zero_of_ge (fun c ↦ (stageIncl g x).coord c.1 c.2)
    (fun i' p hp ↦ ?_) k hk i m hm
  rw [coord_stageIncl, dite_eq_right (not_lt.mpr hp)]

/-- Directional derivative vanishing along the polynomial vector field on $\mathbb{C}^\infty$:
for every odd $k$, $j \ge 1$, and $b \in \mathbb{C}^\infty$, the directional derivative of
$\lambda_{2j+2}$ along `vectorField (derivOp ℂ k hk) ... b` vanishes at $t = 0$. -/
theorem hasDerivAt_evalCInf_lambdaPoly (k : ℕ) (hk : Odd k)
    (j : ℕ) (hj : 0 < j) (b : CInf) :
    HasDerivAt
      (fun t : ℂ ↦ evalCInf (lambdaPoly ℂ j hj)
        (b + t • vectorField (derivOp ℂ k hk) (evalC3_derivOp_X_eq_zero_of_ge k hk) b))
      0 0 := by
  have h := hasDerivAt_evalCInf_vectorField (derivOp ℂ k hk)
    (evalC3_derivOp_X_eq_zero_of_ge k hk) (lambdaPoly ℂ j hj) b
  rwa [invthm_complex k hk j hj, map_zero] at h

/-- Directional derivative vanishing along the polynomial vector field on each finite stage
$\mathbb{C}^{3g}$: for every $g$, odd $k$, $j \ge 1$, and $x \in \mathbb{C}^{3g}$, the
directional derivative of $\lambda_{2j+2}$ along `vectorFieldStage (derivOp ℂ k hk) g x` vanishes
at $t = 0$. -/
theorem hasDerivAt_evalC3_lambdaPoly (g : ℕ) (k : ℕ) (hk : Odd k)
    (j : ℕ) (hj : 0 < j) (x : C3 g) :
    HasDerivAt
      (fun t : ℂ ↦ evalC3 g (lambdaPoly ℂ j hj)
        (x + t • vectorFieldStage (derivOp ℂ k hk) g x))
      0 0 := by
  have h := hasDerivAt_evalCInf_lambdaPoly k hk j hj (stageIncl g x)
  have hfun :
      (fun t : ℂ ↦ evalCInf (lambdaPoly ℂ j hj)
        (stageIncl g x + t • vectorField (derivOp ℂ k hk)
          (evalC3_derivOp_X_eq_zero_of_ge k hk) (stageIncl g x))) =
      fun t : ℂ ↦ evalC3 g (lambdaPoly ℂ j hj)
        (x + t • vectorFieldStage (derivOp ℂ k hk) g x) := by
    ext t; rw [vectorField_stageIncl, ← map_smul, ← map_add, ← evalC3_apply]
  rwa [hfun] at h

/-! ### Explicit low-degree invariants $\lambda_4, \lambda_6$ and non-vacuity over `ℂ` -/

private noncomputable def cPolyC : ℂ →+* CoordPoly ℂ := MvPolynomial.C

private lemma quarter_smul_cPolyC_mul (c : ℂ) (p : CoordPoly ℂ) :
    cPolyC (algebraMap ℚ ℂ (1 / 4)) * (cPolyC c * p) = (c / 4 : ℂ) • p := by
  have hq : algebraMap ℚ ℂ (1 / 4) = (1 / 4 : ℂ) := by norm_num
  rw [← mul_assoc, hq, ← map_mul, MvPolynomial.smul_eq_C_mul]; congr 2; ring

private lemma quarter_smul_single (p : CoordPoly ℂ) :
    cPolyC (algebraMap ℚ ℂ (1 / 4)) * p = (1 / 4 : ℂ) • p := by
  rw [← one_mul p, ← map_one cPolyC, quarter_smul_cPolyC_mul 1 p]; norm_num

/-- Explicit formula for the first invariant $\lambda_4 = \frac{1}{2} b_{3,1} - 3 b_{1,1}^2 -
2 b_{1,3}$ over $\mathbb{C}$. -/
theorem lambdaPoly_one_complex :
    lambdaPoly ℂ 1 (by decide) =
      (1 / 2 : ℂ) • bGen ℂ 2 0 - 3 * (bGen ℂ 0 0) ^ 2 - 2 * bGen ℂ 0 1 := by
  rw [lambdaPoly_def]
  change algebraMap ℚ ℂ (1 / 4) • (genRelRHS ℂ).coeff 1 = _
  rw [coeff_genRelRHS_one, MvPolynomial.smul_eq_C_mul]
  change cPolyC (algebraMap ℚ ℂ (1 / 4)) *
    (cPolyC 2 * bGen ℂ 2 0 - cPolyC 12 * (bGen ℂ 0 0) ^ 2 - cPolyC 8 * bGen ℂ 0 1) = _
  rw [mul_sub, mul_sub, quarter_smul_cPolyC_mul 2, quarter_smul_cPolyC_mul 12,
    quarter_smul_cPolyC_mul 8]
  norm_num; simp only [MvPolynomial.smul_eq_C_mul, map_ofNat]

/-- Non-triviality of $\lambda_4$ over $\mathbb{C}$: `lambdaPoly ℂ 1 (by decide) ≠ 0`. -/
theorem lambdaPoly_one_ne_zero : lambdaPoly ℂ 1 (by decide) ≠ 0 := by
  intro h; rw [lambdaPoly_one_complex] at h
  have hev := congrArg (MvPolynomial.eval fun c : Fin 3 × ℕ ↦ if c = (2, 0) then (1 : ℂ) else 0) h
  simp only [map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.smul_eq_C_mul,
    MvPolynomial.eval_C, bGen_def, MvPolynomial.eval_X, map_zero] at hev
  norm_num at hev

/-- Explicit formula for the second invariant
$\lambda_6 = \frac{1}{4} b_{2,1}^2 + \frac{1}{2} b_{3,3} - \frac{1}{2} b_{1,1} b_{3,1} +
2 b_{1,1}^3 - 2 b_{1,1} b_{1,3} - 2 b_{1,5}$ over $\mathbb{C}$. -/
theorem lambdaPoly_two_complex :
    lambdaPoly ℂ 2 (by decide) =
      (1 / 4 : ℂ) • (bGen ℂ 1 0) ^ 2 + (1 / 2 : ℂ) • bGen ℂ 2 1 -
        (1 / 2 : ℂ) • (bGen ℂ 0 0 * bGen ℂ 2 0) +
        2 * (bGen ℂ 0 0) ^ 3 - 2 * (bGen ℂ 0 0 * bGen ℂ 0 1) - 2 * bGen ℂ 0 2 := by
  rw [lambdaPoly_def]
  change algebraMap ℚ ℂ (1 / 4) • (genRelRHS ℂ).coeff 2 = _
  rw [coeff_genRelRHS_two, MvPolynomial.smul_eq_C_mul]
  change cPolyC (algebraMap ℚ ℂ (1 / 4)) * ((bGen ℂ 1 0) ^ 2 + cPolyC 2 * bGen ℂ 2 1 -
    cPolyC 2 * (bGen ℂ 0 0 * bGen ℂ 2 0) + cPolyC 8 * (bGen ℂ 0 0) ^ 3 -
    cPolyC 8 * (bGen ℂ 0 0 * bGen ℂ 0 1) - cPolyC 8 * bGen ℂ 0 2) = _
  rw [mul_sub, mul_sub, mul_add, mul_sub, mul_add, quarter_smul_single,
    quarter_smul_cPolyC_mul 2, quarter_smul_cPolyC_mul 2, quarter_smul_cPolyC_mul 8,
    quarter_smul_cPolyC_mul 8, quarter_smul_cPolyC_mul 8]
  norm_num; simp only [MvPolynomial.smul_eq_C_mul, map_ofNat]

/-- Non-triviality of $\lambda_6$ over $\mathbb{C}$: `lambdaPoly ℂ 2 (by decide) ≠ 0`. -/
theorem lambdaPoly_two_ne_zero : lambdaPoly ℂ 2 (by decide) ≠ 0 := by
  intro h; rw [lambdaPoly_two_complex] at h
  have hev := congrArg (MvPolynomial.eval fun c : Fin 3 × ℕ ↦ if c = (2, 1) then (1 : ℂ) else 0) h
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.smul_eq_C_mul,
    MvPolynomial.eval_C, bGen_def, MvPolynomial.eval_X, map_zero] at hev
  norm_num at hev

end

end Papers.arxiv_2512_14605
