module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Mircea Merca, "From
   crank to congruences", arXiv:2505.19991, https://arxiv.org/abs/2505.19991. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_19991.Defs
public import Papers.arxiv_2505_19991.FineCooper

/-!
# Congruences Modulo $2^m$ and Periodicity of $a(\omega_n)$

Complete characterization of the congruences modulo $2^m$ ($m \in \{1, 2, 3, 4\}$) of the sequence
$a(n)$ (`seqANat`) and periodicity of $a(\omega_n)$ modulo $2^m$ from Tewodros Amdeberhan and
Mircea Merca, *From crank to congruences* (`arXiv:2505.19991v1`), proved under standard Lean
axioms:

1. **Formal power-series congruences modulo $2$, $4$, and $16$**: Frobenius reduction
   `seqASeries_zmod_two`, modulo-$4$ Euler reduction `seqASeries_zmod_four`, modulo-$16$ Fine
   reduction `seqASeries_zmod_sixteen`, and exact divisibility in $\mathbb{Z}\llbracket X\rrbracket$
   (`exists_seqASeries_sub_two_mul_pentagonalSeries_sub_fineSeries`).
2. **Coefficient congruences on and off generalized pentagonal numbers**:
   `seqANat_eq_zero_mod_sixteen_of_not_mem_range_omegaNat`, `seqANat_pentagonal_modEq_sixteen`,
   `seqANat_omegaNat_modEq_sixteen`, `seqANat_omegaNat_modEq_eight`,
   `seqANat_omegaNat_modEq_four`, and `seqANat_omegaNat_modEq_two`.
3. **Complete residue-class characterization modulo $2^m$ and periodicity**:
   `seqANat_modEq_zero_pow_two_iff`, `seqANat_omegaNat_modEq_one_iff`,
   `seqANat_omegaNat_modEq_three_iff`, `seqANat_omegaNat_modEq_five_iff`,
   `seqANat_omegaNat_modEq_seven_iff`, `seqANat_omegaNat_modEq_nine_iff`,
   `seqANat_omegaNat_modEq_eleven_iff`, `seqANat_omegaNat_modEq_thirteen_iff`,
   `seqANat_omegaNat_modEq_fifteen_iff`, and `seqANat_omegaNat_add_two_pow_modEq`.

## Main declarations

* `Papers.«arxiv-2505.19991».expand_two_zmod_two`,
  `Papers.«arxiv-2505.19991».seqASeries_zmod_two`,
  `Papers.«arxiv-2505.19991».crankParitySeries_mul_pentagonalSeries_zmod_two`,
  `Papers.«arxiv-2505.19991».seqASeries_zmod_four`,
  `Papers.«arxiv-2505.19991».seqASeries_zmod_sixteen`,
  `Papers.«arxiv-2505.19991».exists_seqASeries_sub_two_mul_pentagonalSeries_sub_fineSeries`.
* `Papers.«arxiv-2505.19991».seqANat_eq_zero_mod_sixteen_of_not_mem_range_omegaNat`,
  `Papers.«arxiv-2505.19991».seqANat_pentagonal_modEq_sixteen`,
  `Papers.«arxiv-2505.19991».seqANat_omegaNat_modEq_sixteen`,
  `Papers.«arxiv-2505.19991».seqANat_omegaNat_modEq_eight`,
  `Papers.«arxiv-2505.19991».seqANat_omegaNat_modEq_four`,
  `Papers.«arxiv-2505.19991».seqANat_omegaNat_modEq_two`,
  `Papers.«arxiv-2505.19991».seqANat_mod_two_eq_one_iff`.
* `Papers.«arxiv-2505.19991».seqANat_modEq_zero_pow_two_iff`,
  `Papers.«arxiv-2505.19991».seqANat_omegaNat_modEq_one_iff`,
  `Papers.«arxiv-2505.19991».seqANat_omegaNat_modEq_three_iff`,
  `Papers.«arxiv-2505.19991».seqANat_omegaNat_modEq_five_iff`,
  `Papers.«arxiv-2505.19991».seqANat_omegaNat_modEq_seven_iff`,
  `Papers.«arxiv-2505.19991».seqANat_omegaNat_modEq_nine_iff`,
  `Papers.«arxiv-2505.19991».seqANat_omegaNat_modEq_eleven_iff`,
  `Papers.«arxiv-2505.19991».seqANat_omegaNat_modEq_thirteen_iff`,
  `Papers.«arxiv-2505.19991».seqANat_omegaNat_modEq_fifteen_iff`,
  `Papers.«arxiv-2505.19991».seqANat_omegaNat_add_two_pow_modEq`.

## Source correspondence

* `main.tex` (`arXiv:2505.19991v1`), Section 1, Theorem 4 (a)--(h)
  (lines 237--253) and Corollary 5 (lines 257--259).
* `main.tex` (`arXiv:2505.19991v1`), Section 4 (lines 417--519):
  generating-function congruences modulo $2$ (line 441), $4$ (line 460), $8$ (line 486), and $16$
  (lines 509--518).
-/

public section

namespace Papers.arxiv_2505_19991

open scoped PowerSeries

/-! ### Part 1: Formal Power-Series Divisibility Modulo $2$, $4$, and $16$ -/

private lemma frobenius_zmod_two : frobenius (ZMod 2) 2 = RingHom.id (ZMod 2) := by
  ext x; fin_cases x <;> rfl

/-- Frobenius squaring of formal power series over $\mathbb{Z}/2\mathbb{Z}$:
$\mathrm{expand}_2(f) = f^2$ in `(ZMod 2)⟦X⟧`. -/
theorem expand_two_zmod_two (f : (ZMod 2)⟦X⟧) :
    PowerSeries.expand 2 (NeZero.ne 2) f = f ^ 2 := by
  simpa only [frobenius_zmod_two, PowerSeries.map_id, id_eq] using
    PowerSeries.map_frobenius_expand (R := ZMod 2) (p := 2) (NeZero.ne 2) (f := f)

/-- Over $\mathbb{Z}/2\mathbb{Z}$, the generating series `seqASeries (ZMod 2)` coincides with
Euler's pentagonal series $(X; X)_\infty$. -/
theorem seqASeries_zmod_two :
    seqASeries (ZMod 2) = PowerSeries.pentagonalSeries (ZMod 2) := by
  have hcube := seqASeries_mul_pentagonalSeries_cube (ZMod 2)
  have hexp : PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries (ZMod 2)) =
      PowerSeries.pentagonalSeries (ZMod 2) ^ 2 :=
    expand_two_zmod_two (PowerSeries.pentagonalSeries (ZMod 2))
  rw [hexp, show (PowerSeries.pentagonalSeries (ZMod 2) ^ 2) ^ 2 =
    PowerSeries.pentagonalSeries (ZMod 2) * PowerSeries.pentagonalSeries (ZMod 2) ^ 3 by ring]
    at hcube
  exact ((PowerSeries.isUnit_pentagonalSeries (ZMod 2)).pow 3).mul_right_cancel hcube

/-- Over $\mathbb{Z}/2\mathbb{Z}$, the crank parity series `crankParitySeries (ZMod 2)` is the
multiplicative inverse of Euler's pentagonal series $(X; X)_\infty$. -/
theorem crankParitySeries_mul_pentagonalSeries_zmod_two :
    crankParitySeries (ZMod 2) * PowerSeries.pentagonalSeries (ZMod 2) = 1 := by
  have hrec := crankParitySeries_sub_two_X_mul_seqASeries (ZMod 2)
  have h2z : (2 : (ZMod 2)⟦X⟧) = 0 := by
    rw [← map_ofNat (PowerSeries.C (R := ZMod 2)), show (2 : ZMod 2) = 0 from rfl, map_zero]
  rwa [h2z, zero_mul, sub_zero, seqASeries_zmod_two] at hrec

private lemma exists_pentagonal_sq_mul_inv_expand_two_eq_one_add_two_mul :
    ∃ S : ℤ⟦X⟧,
      PowerSeries.pentagonalSeries ℤ ^ 2 *
        PowerSeries.invOfUnit
          (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ)) 1 =
        1 + 2 * S := by
  set f₁ : ℤ⟦X⟧ := PowerSeries.pentagonalSeries ℤ
  set f₂ : ℤ⟦X⟧ := PowerSeries.expand 2 (NeZero.ne 2) f₁
  have hf₂_cc : PowerSeries.constantCoeff f₂ = 1 := by
    rw [PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_pentagonalSeries]
  set h : ℤ⟦X⟧ := f₁ ^ 2 * PowerSeries.invOfUnit f₂ 1
  set φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  have hφ_f₁ : PowerSeries.map φ f₁ = PowerSeries.pentagonalSeries (ZMod 2) :=
    PowerSeries.map_pentagonalSeries φ
  have hφ_f₂ : PowerSeries.map φ f₂ = PowerSeries.pentagonalSeries (ZMod 2) ^ 2 := by
    rw [PowerSeries.map_expand, hφ_f₁, expand_two_zmod_two]
  have hφ_h : PowerSeries.map φ h = 1 := by
    dsimp only [h]
    rw [map_mul, map_pow, hφ_f₁, map_invOfUnit_one φ hf₂_cc, hφ_f₂]
    exact PowerSeries.mul_invOfUnit (PowerSeries.pentagonalSeries (ZMod 2) ^ 2) 1 (by simp)
  have hdvd : ∀ m : ℕ, (2 : ℤ) ∣ PowerSeries.coeff m (h - 1) := fun m ↦ by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hm := congrArg (PowerSeries.coeff m)
      (show PowerSeries.map φ (h - 1) = 0 by rw [map_sub, hφ_h, map_one, sub_self])
    simpa only [PowerSeries.coeff_map, map_zero, φ, Int.coe_castRingHom] using hm
  refine ⟨PowerSeries.mk fun m ↦ PowerSeries.coeff m (h - 1) / 2, ?_⟩
  ext m
  have hmul : 2 * (PowerSeries.coeff m (h - 1) / 2) = PowerSeries.coeff m (h - 1) :=
    Int.mul_ediv_cancel' (hdvd m)
  have hc2 : PowerSeries.coeff m (2 * PowerSeries.mk fun k ↦ PowerSeries.coeff k (h - 1) / 2) =
      2 * (PowerSeries.coeff m (h - 1) / 2) := by
    rw [show (2 : ℤ⟦X⟧) = PowerSeries.C (2 : ℤ) by simp, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk]
  rw [map_add, hc2, hmul, map_sub]; ring

private lemma seqASeries_and_fineSeries_via_ratio :
    let f₁ : ℤ⟦X⟧ := PowerSeries.pentagonalSeries ℤ
    let f₂ : ℤ⟦X⟧ := PowerSeries.expand 2 (NeZero.ne 2) f₁
    let h : ℤ⟦X⟧ := f₁ ^ 2 * PowerSeries.invOfUnit f₂ 1
    seqASeries ℤ * h ^ 2 = f₁ ∧ f₁ * h ^ 2 = fineSeries ℤ := by
  intro f₁ f₂ h
  have hf₂_cc : PowerSeries.constantCoeff f₂ = 1 := by
    rw [PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_pentagonalSeries]
  have hf₂_unit : IsUnit (f₂ ^ 2) :=
    (PowerSeries.isUnit_iff_constantCoeff.mpr (hf₂_cc ▸ isUnit_one)).pow 2
  have hmul_f₂ : h * f₂ = f₁ ^ 2 := by
    dsimp only [h]
    rw [mul_assoc, mul_comm (PowerSeries.invOfUnit f₂ 1) f₂,
      PowerSeries.mul_invOfUnit f₂ 1 hf₂_cc, mul_one]
  refine ⟨hf₂_unit.mul_right_cancel ?_, hf₂_unit.mul_right_cancel ?_⟩
  · calc seqASeries ℤ * h ^ 2 * f₂ ^ 2
        = seqASeries ℤ * (h * f₂) ^ 2 := by ring
      _ = (seqASeries ℤ * f₁ ^ 3) * f₁ := by rw [hmul_f₂]; ring
      _ = f₁ * f₂ ^ 2 := by
          rw [seqASeries_mul_pentagonalSeries_cube ℤ]
          change f₂ ^ 2 * f₁ = f₁ * f₂ ^ 2; ring
  · calc f₁ * h ^ 2 * f₂ ^ 2
        = f₁ * (h * f₂) ^ 2 := by ring
      _ = f₁ ^ 5 := by rw [hmul_f₂]; ring
      _ = fineSeries ℤ * f₂ ^ 2 := by
          rw [pentagonalSeries_pow_five_eq_mul_fineSeries ℤ]
          change f₂ ^ 2 * fineSeries ℤ = fineSeries ℤ * f₂ ^ 2; ring

/-- Over $\mathbb{Z}/4\mathbb{Z}$, the generating series `seqASeries (ZMod 4)` coincides with
Euler's pentagonal series $(X; X)_\infty$. -/
theorem seqASeries_zmod_four :
    seqASeries (ZMod 4) = PowerSeries.pentagonalSeries (ZMod 4) := by
  obtain ⟨S, hS⟩ := exists_pentagonal_sq_mul_inv_expand_two_eq_one_add_two_mul
  have hAf := seqASeries_and_fineSeries_via_ratio.1
  rw [hS] at hAf
  have hmod4 : PowerSeries.pentagonalSeries ℤ =
      seqASeries ℤ + 4 * (seqASeries ℤ * (S * (1 + S))) := by
    linear_combination -hAf
  have hm := congrArg (PowerSeries.map (Int.castRingHom (ZMod 4))) hmod4
  have h4z : (4 : (ZMod 4)⟦X⟧) = 0 := by
    rw [← map_ofNat (PowerSeries.C (R := ZMod 4)), show (4 : ZMod 4) = 0 from rfl, map_zero]
  simpa only [PowerSeries.map_pentagonalSeries, map_add, map_mul, map_seqASeries, map_ofNat, h4z,
    zero_mul, add_zero] using hm.symm

/-- Exact divisibility by $16$ in $\mathbb{Z}\llbracket X\rrbracket$ of
`seqASeries ℤ - (2 * pentagonalSeries ℤ - fineSeries ℤ)`. -/
theorem exists_seqASeries_sub_two_mul_pentagonalSeries_sub_fineSeries :
    ∃ Q : ℤ⟦X⟧,
      seqASeries ℤ - (2 * PowerSeries.pentagonalSeries ℤ - fineSeries ℤ) = 16 * Q := by
  obtain ⟨S, hS⟩ := exists_pentagonal_sq_mul_inv_expand_two_eq_one_add_two_mul
  obtain ⟨hAf, hfine⟩ := seqASeries_and_fineSeries_via_ratio
  set h : ℤ⟦X⟧ := PowerSeries.pentagonalSeries ℤ ^ 2 *
    PowerSeries.invOfUnit (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ)) 1
  refine ⟨seqASeries ℤ * (S * (1 + S)) ^ 2, ?_⟩
  calc seqASeries ℤ - (2 * PowerSeries.pentagonalSeries ℤ - fineSeries ℤ)
      = seqASeries ℤ - (2 * (seqASeries ℤ * h ^ 2) - (seqASeries ℤ * h ^ 2) * h ^ 2) := by
          rw [← hAf, ← hfine, ← hAf]
    _ = seqASeries ℤ * (h ^ 2 - 1) ^ 2 := by ring
    _ = 16 * (seqASeries ℤ * (S * (1 + S)) ^ 2) := by rw [hS]; ring

/-- Over $\mathbb{Z}/16\mathbb{Z}$, `seqASeries (ZMod 16)` equals
`2 * pentagonalSeries (ZMod 16) - fineSeries (ZMod 16)`. -/
theorem seqASeries_zmod_sixteen :
    seqASeries (ZMod 16) = 2 * PowerSeries.pentagonalSeries (ZMod 16) - fineSeries (ZMod 16) := by
  obtain ⟨Q, hQ⟩ := exists_seqASeries_sub_two_mul_pentagonalSeries_sub_fineSeries
  have hm := congrArg (PowerSeries.map (Int.castRingHom (ZMod 16))) (eq_add_of_sub_eq hQ)
  have h16z : (16 : (ZMod 16)⟦X⟧) = 0 := by
    rw [← map_ofNat (PowerSeries.C (R := ZMod 16)), show (16 : ZMod 16) = 0 from rfl, map_zero]
  simpa only [map_seqASeries, map_add, map_sub, map_mul, map_ofNat,
    PowerSeries.map_pentagonalSeries, map_fineSeries, h16z, zero_mul, zero_add] using hm

private lemma sixteen_dvd_coeff_seqASeries_sub (n : ℕ) :
    (16 : ℤ) ∣ (seqANat n : ℤ) -
      (2 * PowerSeries.coeff n (PowerSeries.pentagonalSeries ℤ) -
        PowerSeries.coeff n (fineSeries ℤ)) := by
  obtain ⟨Q, hQ⟩ := exists_seqASeries_sub_two_mul_pentagonalSeries_sub_fineSeries
  refine ⟨PowerSeries.coeff n Q, ?_⟩
  have hn := congrArg (PowerSeries.coeff n) hQ
  simpa only [map_sub, coeff_seqASeries, show (2 : ℤ⟦X⟧) = PowerSeries.C (2 : ℤ) by simp,
    show (16 : ℤ⟦X⟧) = PowerSeries.C (16 : ℤ) by simp, PowerSeries.coeff_C_mul] using hn

/-! ### Part 2: Generating-Function Coefficient Congruences Modulo $16$, $8$, $4$, and $2$ -/

/-- If `n` is not a generalized pentagonal number, then `seqANat n` is congruent to `0` modulo
`16`. -/
theorem seqANat_eq_zero_mod_sixteen_of_not_mem_range_omegaNat {n : ℕ}
    (hn : n ∉ Set.range omegaNat) :
    seqANat n ≡ 0 [MOD 16] := by
  have hnp : n ∉ Set.range pentagonal := by rwa [← range_omegaNat_eq_range_pentagonal]
  have hdvd := sixteen_dvd_coeff_seqASeries_sub n
  rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hnp, coeff_fineSeries_eq_zero ℤ hnp] at hdvd
  norm_num at hdvd
  have hdvd_nat : 16 ∣ seqANat n := Int.ofNat_dvd.mp hdvd
  exact Nat.modEq_zero_iff_dvd.mpr hdvd_nat

/-- Bilateral pentagonal congruence for $a(k(3k - 1)/2)$ modulo $16$: for every $z \in \mathbb{Z}$,
$a(\mathrm{pentagonal}(z)) \equiv 6z - 1 + 2(-1)^z \pmod{16}$. -/
theorem seqANat_pentagonal_modEq_sixteen (z : ℤ) :
    (seqANat (pentagonal z) : ℤ) ≡ 6 * z - 1 + 2 * (z.negOnePow : ℤ) [ZMOD 16] := by
  rw [Int.modEq_iff_dvd]
  obtain ⟨q, hq⟩ := sixteen_dvd_coeff_seqASeries_sub (pentagonal z)
  rw [PowerSeries.coeff_pentagonalSeries_pentagonal, coeff_fineSeries_pentagonal,
    Int.cast_id, Int.cast_id] at hq
  exact ⟨-q, by linarith⟩

private lemma negOnePow_int_natCast (r : ℕ) : (((r : ℤ).negOnePow : ℤˣ) : ℤ) = (-1 : ℤ) ^ r := by
  induction r with
  | zero => rfl
  | succ r ih => push_cast; rw [Int.negOnePow_add, Units.val_mul, ih, pow_succ]; rfl

/-- Explicit congruence modulo $16$ for $a(\omega_n)$ at every $n \in \mathbb{N}$:
$a(\omega_n) \equiv 2(-1)^{n(n+1)/2} - (-1)^n (3n + 1) + \frac{1 - (-1)^n}{2} \pmod{16}$. -/
theorem seqANat_omegaNat_modEq_sixteen (n : ℕ) :
    (seqANat (omegaNat n) : ℤ) ≡
      2 * (-1 : ℤ) ^ (n * (n + 1) / 2) - (-1 : ℤ) ^ n * (3 * (n : ℤ) + 1) +
        (1 - (-1 : ℤ) ^ n) / 2 [ZMOD 16] := by
  rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
  · have hp := seqANat_pentagonal_modEq_sixteen (-(r : ℤ))
    rw [← omegaNat_two_mul_eq_pentagonal r, Int.negOnePow_neg, negOnePow_int_natCast] at hp
    have htri : (2 * r) * (2 * r + 1) / 2 = 2 * (r * r) + r := by
      have : (2 * r) * (2 * r + 1) = 2 * (2 * (r * r) + r) := by ring
      omega
    have hs1 : (-1 : ℤ) ^ ((2 * r) * (2 * r + 1) / 2) = (-1 : ℤ) ^ r := by
      rw [htri, pow_add, pow_mul]; norm_num
    have hs2 : (-1 : ℤ) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
    have hrhs : 2 * (-1 : ℤ) ^ ((2 * r) * (2 * r + 1) / 2) -
        (-1 : ℤ) ^ (2 * r) * (3 * ((2 * r : ℕ) : ℤ) + 1) +
        (1 - (-1 : ℤ) ^ (2 * r)) / 2 =
        6 * -(r : ℤ) - 1 + 2 * (-1 : ℤ) ^ r := by
      rw [hs1, hs2]; push_cast; norm_num; ring
    rwa [hrhs]
  · have h2r1 : 2 * r + 1 = 2 * (r + 1) - 1 := by omega
    have hp := seqANat_pentagonal_modEq_sixteen ((r + 1 : ℕ) : ℤ)
    rw [← omegaNat_two_mul_sub_one_eq_pentagonal (Nat.succ_pos r), ← h2r1,
      negOnePow_int_natCast] at hp
    have htri : (2 * r + 1) * (2 * r + 1 + 1) / 2 = 2 * (r * (r + 1)) + (r + 1) := by
      have : (2 * r + 1) * (2 * r + 1 + 1) = 2 * (2 * (r * (r + 1)) + (r + 1)) := by ring
      omega
    have hs1 : (-1 : ℤ) ^ ((2 * r + 1) * (2 * r + 1 + 1) / 2) = (-1 : ℤ) ^ (r + 1) := by
      rw [htri, pow_add, pow_mul]; norm_num
    have hs2 : (-1 : ℤ) ^ (2 * r + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    have hrhs : 2 * (-1 : ℤ) ^ ((2 * r + 1) * (2 * r + 1 + 1) / 2) -
        (-1 : ℤ) ^ (2 * r + 1) * (3 * ((2 * r + 1 : ℕ) : ℤ) + 1) +
        (1 - (-1 : ℤ) ^ (2 * r + 1)) / 2 =
        6 * ((r + 1 : ℕ) : ℤ) - 1 + 2 * (-1 : ℤ) ^ (r + 1) := by
      rw [hs1, hs2]; push_cast; norm_num; ring
    rwa [hrhs]

private def omegaMod16Val (r : ℕ) : ℕ :=
  match r with
  | 0 => 1  | 1 => 3  | 2 => 7  | 3 => 13
  | 4 => 5  | 5 => 15 | 6 => 11 | 7 => 9
  | 8 => 9  | 9 => 11 | 10 => 15 | 11 => 5
  | 12 => 13 | 13 => 7 | 14 => 3 | _ => 1

private def omegaRhs16 (n : ℕ) : ℤ :=
  2 * (-1 : ℤ) ^ (n * (n + 1) / 2) - (-1 : ℤ) ^ n * (3 * (n : ℤ) + 1) + (1 - (-1 : ℤ) ^ n) / 2

private lemma neg_one_pow_tri_add_eight_mul (q r : ℕ) :
    (-1 : ℤ) ^ ((8 * q + r) * (8 * q + r + 1) / 2) = (-1 : ℤ) ^ (r * (r + 1) / 2) := by
  have h2 := two_mul_triangularNat r
  rw [triangularNat_def] at h2
  have heq : (8 * q + r) * (8 * q + r + 1) / 2 =
      2 * (16 * q * q + 4 * q * r + 2 * q) + r * (r + 1) / 2 := by
    have : (8 * q + r) * (8 * q + r + 1) =
        2 * (2 * (16 * q * q + 4 * q * r + 2 * q) + r * (r + 1) / 2) := by linarith
    omega
  rw [heq, pow_add, pow_mul]; norm_num

private lemma omegaRhs16_modEq_mod_sixteen (n : ℕ) :
    omegaRhs16 n ≡ omegaRhs16 (n % 16) [ZMOD 16] := by
  set q := n / 16
  set r := n % 16
  have hn : n = 16 * q + r := (Nat.div_add_mod n 16).symm
  conv_lhs => rw [hn]
  have hs_tri : (-1 : ℤ) ^ ((16 * q + r) * (16 * q + r + 1) / 2) =
      (-1 : ℤ) ^ (r * (r + 1) / 2) := by
    simpa only [show 8 * (2 * q) = 16 * q by ring] using neg_one_pow_tri_add_eight_mul (2 * q) r
  have hs_par : (-1 : ℤ) ^ (16 * q + r) = (-1 : ℤ) ^ r := by
    rw [pow_add, show 16 * q = 2 * (8 * q) by ring, pow_mul]; norm_num
  rw [Int.modEq_iff_dvd]
  dsimp only [omegaRhs16]
  rw [hs_tri, hs_par]
  refine ⟨3 * (-1 : ℤ) ^ r * (q : ℤ), ?_⟩
  push_cast; ring

private lemma seqANat_omegaNat_modEq_omegaMod16Val (n : ℕ) :
    seqANat (omegaNat n) ≡ omegaMod16Val (n % 16) [MOD 16] := by
  rw [← Int.natCast_modEq_iff]
  refine ((seqANat_omegaNat_modEq_sixteen n).trans (omegaRhs16_modEq_mod_sixteen n)).trans ?_
  set r := n % 16
  have hr : r < 16 := Nat.mod_lt n (by decide)
  interval_cases r <;> decide

private lemma neg_one_pow_omegaNat_mod_eight (n : ℕ) :
    (-1 : ℤ) ^ omegaNat n = (-1 : ℤ) ^ omegaNat (n % 8) := by
  set q := n / 8
  set r := n % 8
  have hn : n = 8 * q + r := (Nat.div_add_mod n 8).symm
  conv_lhs => rw [hn]
  have h1 : (8 * q + r + 1) / 2 = 4 * q + (r + 1) / 2 := by omega
  have h2 : (3 * (8 * q + r) + 2) / 2 = 12 * q + (3 * r + 2) / 2 := by omega
  have hw := two_mul_omegaNat (8 * q + r)
  have hwr := two_mul_omegaNat r
  rw [h1, h2] at hw
  have heq : omegaNat (8 * q + r) =
      2 * (12 * q * q + q * ((3 * r + 2) / 2) + 3 * q * ((r + 1) / 2)) + omegaNat r := by
    linarith
  rw [heq, pow_add, pow_mul]; norm_num

/-- Explicit congruence modulo $8$ for $a(\omega_n)$ at every $n \in \mathbb{N}$:
$a(\omega_n) \equiv (-1)^{n(n+1)/2} \bigl(2(-1)^{\omega_n} - 1\bigr) \pmod{8}$. -/
theorem seqANat_omegaNat_modEq_eight (n : ℕ) :
    (seqANat (omegaNat n) : ℤ) ≡
      (-1 : ℤ) ^ (n * (n + 1) / 2) * (2 * (-1 : ℤ) ^ omegaNat n - 1) [ZMOD 8] := by
  have h8 : (seqANat (omegaNat n) : ℤ) ≡ (omegaMod16Val (n % 16) : ℤ) [ZMOD 8] :=
    Int.ModEq.of_dvd (by decide : (8 : ℤ) ∣ 16)
      (Int.natCast_modEq_iff.mpr (seqANat_omegaNat_modEq_omegaMod16Val n))
  have htri : (-1 : ℤ) ^ (n * (n + 1) / 2) = (-1 : ℤ) ^ ((n % 8) * (n % 8 + 1) / 2) := by
    conv_lhs => rw [(Nat.div_add_mod n 8).symm]
    exact neg_one_pow_tri_add_eight_mul (n / 8) (n % 8)
  rw [htri, neg_one_pow_omegaNat_mod_eight n]
  have hm8 : n % 8 = (n % 16) % 8 := (Nat.mod_mod_of_dvd n (by decide : 8 ∣ 16)).symm
  rw [hm8]
  refine h8.trans ?_
  set u := n % 16
  have hu : u < 16 := Nat.mod_lt n (by decide)
  interval_cases u <;> decide

/-- Explicit congruence modulo $4$ for $a(\omega_n)$ at every $n \in \mathbb{N}$:
$a(\omega_n) \equiv (-1)^{n(n+1)/2} \pmod{4}$. -/
theorem seqANat_omegaNat_modEq_four (n : ℕ) :
    (seqANat (omegaNat n) : ℤ) ≡ (-1 : ℤ) ^ (n * (n + 1) / 2) [ZMOD 4] := by
  have h4 : (seqANat (omegaNat n) : ℤ) ≡
      (-1 : ℤ) ^ (n * (n + 1) / 2) * (2 * (-1 : ℤ) ^ omegaNat n - 1) [ZMOD 4] :=
    Int.ModEq.of_dvd (by decide : (4 : ℤ) ∣ 8) (seqANat_omegaNat_modEq_eight n)
  have hunit : 2 * (-1 : ℤ) ^ omegaNat n - 1 ≡ 1 [ZMOD 4] := by
    rcases Nat.even_or_odd' (omegaNat n) with ⟨k, hk | hk⟩ <;> rw [hk]
    · rw [pow_mul]; norm_num
    · rw [pow_add, pow_mul]; norm_num; decide
  simpa only [mul_one] using h4.trans (Int.ModEq.mul_left _ hunit)

/-- Explicit congruence modulo $2$ for $a(\omega_n)$ at every $n \in \mathbb{N}$:
$a(\omega_n) \equiv (-1)^{n(n+1)/2} \pmod{2}$. -/
theorem seqANat_omegaNat_modEq_two (n : ℕ) :
    (seqANat (omegaNat n) : ℤ) ≡ (-1 : ℤ) ^ (n * (n + 1) / 2) [ZMOD 2] :=
  Int.ModEq.of_dvd (by decide : (2 : ℤ) ∣ 4) (seqANat_omegaNat_modEq_four n)

private lemma seqANat_omegaNat_mod_two (n : ℕ) : seqANat (omegaNat n) % 2 = 1 := by
  have h : (seqANat (omegaNat n) : ℤ) ≡ 1 [ZMOD 2] := by
    refine (seqANat_omegaNat_modEq_two n).trans ?_
    rcases Nat.even_or_odd' (n * (n + 1) / 2) with ⟨k, hk | hk⟩ <;> rw [hk]
    · rw [pow_mul]; norm_num
    · rw [pow_add, pow_mul]; norm_num; decide
  have hnat : seqANat (omegaNat n) ≡ 1 [MOD 2] := Int.natCast_modEq_iff.mp h
  simpa only [Nat.ModEq] using hnat

/-! ### Part 3: Complete Residue Characterization Modulo $2^m$ and Periodicity -/

private lemma omegaNat_residue_iff {n : ℕ} {m c : ℕ} (hdvd : 2 ^ m ∣ 16) (a b : ℤ)
    (htab : ∀ r : ℕ, r < 16 →
      (omegaMod16Val r ≡ c [MOD 2 ^ m] ↔
        (r : ℤ) ≡ a [ZMOD (2 ^ m : ℤ)] ∨ (r : ℤ) ≡ b [ZMOD (2 ^ m : ℤ)])) :
    seqANat (omegaNat n) ≡ c [MOD 2 ^ m] ↔
      (n : ℤ) ≡ a [ZMOD (2 ^ m : ℤ)] ∨ (n : ℤ) ≡ b [ZMOD (2 ^ m : ℤ)] := by
  have hval : seqANat (omegaNat n) ≡ omegaMod16Val (n % 16) [MOD 2 ^ m] :=
    Nat.ModEq.of_dvd hdvd (seqANat_omegaNat_modEq_omegaMod16Val n)
  have hdvdZ : (2 ^ m : ℤ) ∣ 16 := by exact_mod_cast hdvd
  have hnZ : (n : ℤ) ≡ ((n % 16 : ℕ) : ℤ) [ZMOD (2 ^ m : ℤ)] := by
    refine Int.ModEq.of_dvd hdvdZ ?_
    rw [show (16 : ℤ) = ((16 : ℕ) : ℤ) from rfl, Int.natCast_modEq_iff]
    exact (Nat.mod_modEq n 16).symm
  have hL : seqANat (omegaNat n) ≡ c [MOD 2 ^ m] ↔ omegaMod16Val (n % 16) ≡ c [MOD 2 ^ m] :=
    ⟨fun h ↦ hval.symm.trans h, fun h ↦ hval.trans h⟩
  have hR : ((n : ℤ) ≡ a [ZMOD (2 ^ m : ℤ)] ∨ (n : ℤ) ≡ b [ZMOD (2 ^ m : ℤ)]) ↔
      (((n % 16 : ℕ) : ℤ) ≡ a [ZMOD (2 ^ m : ℤ)] ∨
        ((n % 16 : ℕ) : ℤ) ≡ b [ZMOD (2 ^ m : ℤ)]) :=
    or_congr ⟨fun h ↦ hnZ.symm.trans h, fun h ↦ hnZ.trans h⟩
      ⟨fun h ↦ hnZ.symm.trans h, fun h ↦ hnZ.trans h⟩
  exact hL.trans ((htab (n % 16) (Nat.mod_lt n (by decide))).trans hR.symm)

/-- For $m \in \{1, 2, 3, 4\}$, $a(n) \equiv 0 \pmod{2^m}$ holds if and only if $n$ is not in the
range of the generalized pentagonal sequence `omegaNat`. -/
theorem seqANat_modEq_zero_pow_two_iff {n m : ℕ} (hm : m ∈ ({1, 2, 3, 4} : Set ℕ)) :
    seqANat n ≡ 0 [MOD 2 ^ m] ↔ n ∉ Set.range omegaNat := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  have hdvd16 : 2 ^ m ∣ 16 := by rcases hm with rfl | rfl | rfl | rfl <;> decide
  have h2dvd : 2 ∣ 2 ^ m := by rcases hm with rfl | rfl | rfl | rfl <;> decide
  refine ⟨fun h0 ⟨k, hk⟩ ↦ ?_, fun hn ↦
    Nat.ModEq.of_dvd hdvd16 (seqANat_eq_zero_mod_sixteen_of_not_mem_range_omegaNat hn)⟩
  subst hk
  have hmod2 : seqANat (omegaNat k) ≡ 0 [MOD 2] := Nat.ModEq.of_dvd h2dvd h0
  have h1 := seqANat_omegaNat_mod_two k
  rw [Nat.ModEq, h1] at hmod2
  omega

/-- For $m \in \{1, 2, 3, 4\}$, $a(\omega_n) \equiv 1 \pmod{2^m}$ holds if and only if
$n \equiv -1 \pmod{2^m}$ or $n \equiv 0 \pmod{2^m}$. -/
theorem seqANat_omegaNat_modEq_one_iff {n m : ℕ} (hm : m ∈ ({1, 2, 3, 4} : Set ℕ)) :
    seqANat (omegaNat n) ≡ 1 [MOD 2 ^ m] ↔
      (n : ℤ) ≡ -1 [ZMOD (2 ^ m : ℤ)] ∨ (n : ℤ) ≡ 0 [ZMOD (2 ^ m : ℤ)] := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with rfl | rfl | rfl | rfl <;>
    refine omegaNat_residue_iff (by decide) _ _ (fun r hr ↦ ?_) <;>
    (interval_cases r <;> decide)

/-- For $m \in \{2, 3, 4\}$, $a(\omega_n) \equiv 3 \pmod{2^m}$ holds if and only if
$n \equiv -2 \pmod{2^m}$ or $n \equiv 1 \pmod{2^m}$. -/
theorem seqANat_omegaNat_modEq_three_iff {n m : ℕ} (hm : m ∈ ({2, 3, 4} : Set ℕ)) :
    seqANat (omegaNat n) ≡ 3 [MOD 2 ^ m] ↔
      (n : ℤ) ≡ -2 [ZMOD (2 ^ m : ℤ)] ∨ (n : ℤ) ≡ 1 [ZMOD (2 ^ m : ℤ)] := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with rfl | rfl | rfl <;>
    refine omegaNat_residue_iff (by decide) _ _ (fun r hr ↦ ?_) <;>
    (interval_cases r <;> decide)

/-- For $m \in \{3, 4\}$, $a(\omega_n) \equiv 5 \pmod{2^m}$ holds if and only if
$n \equiv -m - 1 \pmod{2^m}$ or $n \equiv m \pmod{2^m}$. -/
theorem seqANat_omegaNat_modEq_five_iff {n m : ℕ} (hm : m ∈ ({3, 4} : Set ℕ)) :
    seqANat (omegaNat n) ≡ 5 [MOD 2 ^ m] ↔
      (n : ℤ) ≡ -(m : ℤ) - 1 [ZMOD (2 ^ m : ℤ)] ∨ (n : ℤ) ≡ (m : ℤ) [ZMOD (2 ^ m : ℤ)] := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with rfl | rfl <;>
    refine omegaNat_residue_iff (by decide) _ _ (fun r hr ↦ ?_) <;>
    (interval_cases r <;> decide)

/-- For $m \in \{3, 4\}$, $a(\omega_n) \equiv 7 \pmod{2^m}$ holds if and only if
$n \equiv -3 \pmod{2^m}$ or $n \equiv 2 \pmod{2^m}$. -/
theorem seqANat_omegaNat_modEq_seven_iff {n m : ℕ} (hm : m ∈ ({3, 4} : Set ℕ)) :
    seqANat (omegaNat n) ≡ 7 [MOD 2 ^ m] ↔
      (n : ℤ) ≡ -3 [ZMOD (2 ^ m : ℤ)] ∨ (n : ℤ) ≡ 2 [ZMOD (2 ^ m : ℤ)] := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with rfl | rfl <;>
    refine omegaNat_residue_iff (by decide) _ _ (fun r hr ↦ ?_) <;>
    (interval_cases r <;> decide)

/-- $a(\omega_n) \equiv 9 \pmod{2^4}$ holds if and only if $n \equiv -8 \pmod{2^4}$ or
$n \equiv 7 \pmod{2^4}$. -/
theorem seqANat_omegaNat_modEq_nine_iff (n : ℕ) :
    seqANat (omegaNat n) ≡ 9 [MOD 2 ^ 4] ↔
      (n : ℤ) ≡ -8 [ZMOD (2 ^ 4 : ℤ)] ∨ (n : ℤ) ≡ 7 [ZMOD (2 ^ 4 : ℤ)] :=
  omegaNat_residue_iff (by decide) _ _ fun r hr ↦ by interval_cases r <;> decide

/-- $a(\omega_n) \equiv 11 \pmod{2^4}$ holds if and only if $n \equiv -7 \pmod{2^4}$ or
$n \equiv 6 \pmod{2^4}$. -/
theorem seqANat_omegaNat_modEq_eleven_iff (n : ℕ) :
    seqANat (omegaNat n) ≡ 11 [MOD 2 ^ 4] ↔
      (n : ℤ) ≡ -7 [ZMOD (2 ^ 4 : ℤ)] ∨ (n : ℤ) ≡ 6 [ZMOD (2 ^ 4 : ℤ)] :=
  omegaNat_residue_iff (by decide) _ _ fun r hr ↦ by interval_cases r <;> decide

/-- $a(\omega_n) \equiv 13 \pmod{2^4}$ holds if and only if $n \equiv -4 \pmod{2^4}$ or
$n \equiv 3 \pmod{2^4}$. -/
theorem seqANat_omegaNat_modEq_thirteen_iff (n : ℕ) :
    seqANat (omegaNat n) ≡ 13 [MOD 2 ^ 4] ↔
      (n : ℤ) ≡ -4 [ZMOD (2 ^ 4 : ℤ)] ∨ (n : ℤ) ≡ 3 [ZMOD (2 ^ 4 : ℤ)] :=
  omegaNat_residue_iff (by decide) _ _ fun r hr ↦ by interval_cases r <;> decide

/-- $a(\omega_n) \equiv 15 \pmod{2^4}$ holds if and only if $n \equiv -6 \pmod{2^4}$ or
$n \equiv 5 \pmod{2^4}$. -/
theorem seqANat_omegaNat_modEq_fifteen_iff (n : ℕ) :
    seqANat (omegaNat n) ≡ 15 [MOD 2 ^ 4] ↔
      (n : ℤ) ≡ -6 [ZMOD (2 ^ 4 : ℤ)] ∨ (n : ℤ) ≡ 5 [ZMOD (2 ^ 4 : ℤ)] :=
  omegaNat_residue_iff (by decide) _ _ fun r hr ↦ by interval_cases r <;> decide

/-- Periodicity of $a(\omega_n)$ modulo $2^m$: for $m \in \{1, 2, 3, 4\}$,
$a(\omega_{n + 2^m}) \equiv a(\omega_n) \pmod{2^m}$. -/
theorem seqANat_omegaNat_add_two_pow_modEq {n m : ℕ} (hm : m ∈ ({1, 2, 3, 4} : Set ℕ)) :
    seqANat (omegaNat (n + 2 ^ m)) ≡ seqANat (omegaNat n) [MOD 2 ^ m] := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  have hdvd : 2 ^ m ∣ 16 := by rcases hm with rfl | rfl | rfl | rfl <;> decide
  have h1 : seqANat (omegaNat (n + 2 ^ m)) ≡ omegaMod16Val ((n + 2 ^ m) % 16) [MOD 2 ^ m] :=
    Nat.ModEq.of_dvd hdvd (seqANat_omegaNat_modEq_omegaMod16Val (n + 2 ^ m))
  have h2 : seqANat (omegaNat n) ≡ omegaMod16Val (n % 16) [MOD 2 ^ m] :=
    Nat.ModEq.of_dvd hdvd (seqANat_omegaNat_modEq_omegaMod16Val n)
  rw [← Nat.mod_add_mod n 16 (2 ^ m)] at h1
  refine h1.trans (Nat.ModEq.trans ?_ h2.symm)
  set r := n % 16
  have hr : r < 16 := Nat.mod_lt n (by decide)
  rcases hm with rfl | rfl | rfl | rfl <;> (interval_cases r <;> decide)

/-- Parity characterization of $a(n)$: $a(n)$ is odd if and only if $n$ is a generalized
pentagonal number. -/
theorem seqANat_mod_two_eq_one_iff (n : ℕ) :
    seqANat n % 2 = 1 ↔ n ∈ Set.range omegaNat := by
  have h0 := seqANat_modEq_zero_pow_two_iff (n := n) (m := 1) (by simp)
  rw [pow_one, Nat.ModEq, Nat.zero_mod] at h0
  refine ⟨fun h1 ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ seqANat_omegaNat_mod_two k⟩
  by_contra hnot
  have hz := h0.mpr hnot
  omega

/-! ### Part 4: Concrete Benchmark Evaluations -/

/-- Concrete benchmark check: $3 \notin \mathrm{range}(\omega)$ and $a(3) \equiv 0 \pmod{16}$. -/
theorem seqANat_three_modEq_zero_sixteen :
    3 ∉ Set.range omegaNat ∧ seqANat 3 ≡ 0 [MOD 2 ^ 4] := by
  have hnot : 3 ∉ Set.range omegaNat := by
    rintro ⟨k, hk⟩
    have hlt : k < 3 := by
      by_contra hge
      have hmono : omegaNat 3 ≤ omegaNat k := strictMono_omegaNat.monotone (by omega)
      rw [omegaNat_three, hk] at hmono
      omega
    interval_cases k <;> simp [omegaNat_two] at hk
  exact ⟨hnot, (seqANat_modEq_zero_pow_two_iff (m := 4) (by simp)).mpr hnot⟩

/-- Concrete benchmark check: $a(\omega_3) = a(5) \equiv 13 \pmod{16}$. -/
theorem seqANat_omegaNat_three_modEq_thirteen :
    seqANat (omegaNat 3) ≡ 13 [MOD 2 ^ 4] :=
  (seqANat_omegaNat_modEq_thirteen_iff 3).mpr (Or.inr rfl)

/-- Concrete benchmark check: $a(\omega_4) = a(7) \equiv 5 \pmod{16}$. -/
theorem seqANat_omegaNat_four_modEq_five :
    seqANat (omegaNat 4) ≡ 5 [MOD 2 ^ 4] :=
  (seqANat_omegaNat_modEq_five_iff (n := 4) (m := 4) (by simp)).mpr (Or.inr rfl)

/-- Concrete benchmark check: $a(\omega_7) = a(22) \equiv 9 \pmod{16}$. -/
theorem seqANat_omegaNat_seven_modEq_nine :
    seqANat (omegaNat 7) ≡ 9 [MOD 2 ^ 4] :=
  (seqANat_omegaNat_modEq_nine_iff 7).mpr (Or.inr rfl)

end Papers.arxiv_2505_19991
