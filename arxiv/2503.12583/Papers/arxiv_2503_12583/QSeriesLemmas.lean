module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishnu Paudel, James A. Sellers, Haiyang
   Wang, "Extending recent work of Nath, Saikia, and Sarma on $k$-tuple $\ell$-regular
   partitions", arXiv:2503.12583, https://arxiv.org/abs/2503.12583. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.QuintupleSeries
public import Papers.arxiv_2503_12583.Defs

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classical $q$-Series Identities and Congruences for $k$-Tuple $\ell$-Regular Partitions

This module establishes the formal $q$-series identities and prime-power congruences used in the
analysis of $k$-tuple $\ell$-regular partition counts $T_{\ell,k}(n)$ and $T_\ell(n)$:

1. **Euler's pentagonal series** (`hasSum_fSeries_one`, `fSeries_one_eq_tsum`).
2. **Jacobi's cube identity** (`fSeries_one_cube_eq_jacobiCubeSeries`, `hasSum_fSeries_one_cube`,
   `fSeries_one_cube_eq_tsum`).
3. **Euler's fifth-power identity** (`fSeries_one_pow_five_eq_fSeries_two_sq_mul_quintic`,
   `fSeries_one_pow_five_mul_inv_fSeries_two_sq`,
   `fSeries_one_pow_five_mul_inv_fSeries_two_sq_eq_tsum`).
4. **Signed pentagonal product** (`rescale_neg_one_fSeries_one`,
   `signedPentagonalSeries_mul_fSeries_one_mul_fSeries_four`,
   `signedPentagonalSeries_eq_fSeries_two_cube_mul_inv`,
   `tprod_one_sub_neg_X_pow_eq_fSeries_two_cube_mul_inv`).
5. **Gauss's identity** (`fSeries_one_sq_eq_rescale_neg_one_phi_mul_fSeries_two`,
   `fSeries_one_sq_mul_inv_fSeries_two_eq_tsum`,
   `fSeries_one_sq_mul_inv_fSeries_two_eq_one_add_two_tsum`) and its $q \mapsto q^2$ dilation
   (`fSeries_two_sq_eq_expand_two_phi_mul_fSeries_four`,
   `fSeries_two_sq_mul_inv_fSeries_four_eq_one_add_two_tsum`).
6. **Freshman's Dream prime-power congruences** (`fSeries_pow_prime_pow_mod`,
   `fSeries_pow_prime_pow_mul_mod`) and arithmetic progression congruences for
   `regularTupleCount` (`regularTupleCount_prime_pow_dvd`, `regularTupleCount_prime_dvd`,
   `regularTupleCount_prime_dvd_of_not_dvd`).
7. **Parity characterization of $T_2(n)$** (`triRegularSeries_two_mod_two`,
   `triRegularCount_two_mod_two_of_tri`, `triRegularCount_two_mod_two_of_not_tri`,
   `triRegularCount_two_mod_two_iff`, `odd_triRegularCount_two_iff`).
-/

public section

namespace Papers.arxiv_2503_12583

open PowerSeries (X)
open scoped PowerSeries PowerSeries.WithPiTopology

private lemma fSeries_congr (R : Type*) [CommRing R] {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a = b) : fSeries R a ha = fSeries R b hb := by
  subst hab
  rfl

/-! ### Euler's pentagonal series -/

/-- Bilateral `HasSum` expansion of $f_1 = \sum_{m \in \mathbb{Z}} (-1)^m q^{m(3m-1)/2}$. -/
theorem hasSum_fSeries_one (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun m : ℤ ↦ m.negOnePow • (X : R⟦X⟧) ^ pentagonal m)
      (fSeries R 1 one_ne_zero) := by
  rw [fSeries_one]
  refine (PowerSeries.WithPiTopology.hasSum_pentagonalSeries R).congr_fun fun m ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]

/-- Euler's pentagonal number theorem: $f_1 = \sum_{m \in \mathbb{Z}} (-1)^m q^{m(3m-1)/2}$
in `R⟦X⟧`. -/
theorem fSeries_one_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    fSeries R 1 one_ne_zero = ∑' m : ℤ, m.negOnePow • (X : R⟦X⟧) ^ pentagonal m :=
  (hasSum_fSeries_one R).tsum_eq.symm

/-! ### Jacobi's cube identity -/

/-- Identification of $f_1^3$ with `PowerSeries.jacobiCubeSeries R`. -/
theorem fSeries_one_cube_eq_jacobiCubeSeries (R : Type*) [CommRing R] :
    fSeries R 1 one_ne_zero ^ 3 = PowerSeries.jacobiCubeSeries R := by
  rw [fSeries_one, PowerSeries.pentagonalSeries_cube_eq_jacobiCubeSeries]

/-- Series expansion `HasSum` for Jacobi's cube identity
$f_1^3 = \sum_{m \ge 0} (-1)^m (2m + 1) q^{m(m+1)/2}$. -/
theorem hasSum_fSeries_one_cube (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun m : ℕ ↦ ((-1 : R) ^ m * (2 * m + 1 : R)) • (X : R⟦X⟧) ^ (m * (m + 1) / 2))
      (fSeries R 1 one_ne_zero ^ 3) := by
  rw [fSeries_one_cube_eq_jacobiCubeSeries]
  exact PowerSeries.hasSum_jacobiCubeSeries R

/-- Jacobi's cube identity: $f_1^3 = \sum_{m \ge 0} (-1)^m (2m + 1) q^{m(m+1)/2}$ in `R⟦X⟧`. -/
theorem fSeries_one_cube_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    fSeries R 1 one_ne_zero ^ 3 =
      ∑' m : ℕ, ((-1 : R) ^ m * (2 * m + 1 : R)) • (X : R⟦X⟧) ^ (m * (m + 1) / 2) :=
  (hasSum_fSeries_one_cube R).tsum_eq.symm

/-! ### Euler's fifth-power identity -/

/-- Denominator-free Euler fifth-power identity $f_1^5 = f_2^2 \cdot \mathrm{quinticTheta}(q)$. -/
theorem fSeries_one_pow_five_eq_fSeries_two_sq_mul_quintic (R : Type*) [CommRing R] :
    fSeries R 1 one_ne_zero ^ 5 =
      fSeries R 2 (NeZero.ne 2) ^ 2 * PowerSeries.quinticThetaSeries R := by
  rw [fSeries_one, fSeries_def R 2 (NeZero.ne 2)]
  exact PowerSeries.pentagonalSeries_pow_five_eq_expand_two_sq_mul_quinticThetaSeries R

/-- Quotient form of Euler's fifth-power identity:
$f_1^5 / f_2^2 = \mathrm{quinticTheta}(q)$. -/
theorem fSeries_one_pow_five_mul_inv_fSeries_two_sq (R : Type*) [CommRing R] :
    fSeries R 1 one_ne_zero ^ 5 * (↑(isUnit_fSeries R 2 (NeZero.ne 2)).unit⁻¹ : R⟦X⟧) ^ 2 =
      PowerSeries.quinticThetaSeries R := by
  let u : R⟦X⟧ˣ := (isUnit_fSeries R 2 (NeZero.ne 2)).unit
  have hu : (u : R⟦X⟧) = fSeries R 2 (NeZero.ne 2) :=
    (isUnit_fSeries R 2 (NeZero.ne 2)).unit_spec
  rw [fSeries_one_pow_five_eq_fSeries_two_sq_mul_quintic, mul_right_comm, ← mul_pow]
  nth_rw 1 [← hu]
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow, one_mul]

/-- Series expansion of Euler's fifth-power quotient:
$f_1^5 / f_2^2 = \sum_{m \in \mathbb{Z}} (6m + 1) q^{m(3m+1)/2}$. -/
theorem fSeries_one_pow_five_mul_inv_fSeries_two_sq_eq_tsum (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    fSeries R 1 one_ne_zero ^ 5 * (↑(isUnit_fSeries R 2 (NeZero.ne 2)).unit⁻¹ : R⟦X⟧) ^ 2 =
      ∑' m : ℤ, (6 * m + 1 : R) • (X : R⟦X⟧) ^ pentagonal (-m) := by
  rw [fSeries_one_pow_five_mul_inv_fSeries_two_sq, PowerSeries.quinticThetaSeries_eq_tsum]

/-! ### Signed pentagonal product -/

/-- Rescaling $f_1$ by $-1$ recovers `PowerSeries.signedPentagonalSeries R`. -/
theorem rescale_neg_one_fSeries_one (R : Type*) [CommRing R] :
    PowerSeries.rescale (-1) (fSeries R 1 one_ne_zero) = PowerSeries.signedPentagonalSeries R := by
  rw [fSeries_one, PowerSeries.signedPentagonalSeries_def]

/-- Denominator-free signed pentagonal product identity: $(-q; -q)_\infty f_1 f_4 = f_2^3$. -/
theorem signedPentagonalSeries_mul_fSeries_one_mul_fSeries_four (R : Type*) [CommRing R] :
    PowerSeries.signedPentagonalSeries R * fSeries R 1 one_ne_zero * fSeries R 4 (NeZero.ne 4) =
      fSeries R 2 (NeZero.ne 2) ^ 3 := by
  rw [fSeries_one, fSeries_def R 2 (NeZero.ne 2), fSeries_def R 4 (NeZero.ne 4)]
  exact PowerSeries.signedPentagonalSeries_mul_pentagonalSeries_mul_expand_four R

/-- Quotient form of the signed pentagonal product identity:
$(-q; -q)_\infty = f_2^3 / (f_1 f_4)$. -/
theorem signedPentagonalSeries_eq_fSeries_two_cube_mul_inv (R : Type*) [CommRing R] :
    PowerSeries.signedPentagonalSeries R =
      fSeries R 2 (NeZero.ne 2) ^ 3 * (↑(isUnit_fSeries R 1 one_ne_zero).unit⁻¹ : R⟦X⟧) *
        (↑(isUnit_fSeries R 4 (NeZero.ne 4)).unit⁻¹ : R⟦X⟧) := by
  let u₁ : R⟦X⟧ˣ := (isUnit_fSeries R 1 one_ne_zero).unit
  let u₄ : R⟦X⟧ˣ := (isUnit_fSeries R 4 (NeZero.ne 4)).unit
  have hu₁ : (u₁ : R⟦X⟧) = fSeries R 1 one_ne_zero := (isUnit_fSeries R 1 one_ne_zero).unit_spec
  have hu₄ : (u₄ : R⟦X⟧) = fSeries R 4 (NeZero.ne 4) := (isUnit_fSeries R 4 (NeZero.ne 4)).unit_spec
  have hmul := congrArg (· * (↑u₁⁻¹ : R⟦X⟧) * (↑u₄⁻¹ : R⟦X⟧))
    (signedPentagonalSeries_mul_fSeries_one_mul_fSeries_four R)
  have hLHS : PowerSeries.signedPentagonalSeries R * fSeries R 1 one_ne_zero *
        fSeries R 4 (NeZero.ne 4) * (↑u₁⁻¹ : R⟦X⟧) * (↑u₄⁻¹ : R⟦X⟧) =
      PowerSeries.signedPentagonalSeries R := by
    calc PowerSeries.signedPentagonalSeries R * fSeries R 1 one_ne_zero *
          fSeries R 4 (NeZero.ne 4) * (↑u₁⁻¹ : R⟦X⟧) * (↑u₄⁻¹ : R⟦X⟧)
        = PowerSeries.signedPentagonalSeries R * ((u₁ : R⟦X⟧) * (↑u₁⁻¹ : R⟦X⟧)) *
            ((u₄ : R⟦X⟧) * (↑u₄⁻¹ : R⟦X⟧)) := by rw [hu₁, hu₄]; ring
      _ = PowerSeries.signedPentagonalSeries R := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, ← Units.val_mul, mul_inv_cancel,
            Units.val_one, mul_one, mul_one]
  rw [← hLHS]
  exact hmul

/-- Infinite product form of the signed pentagonal identity:
$\prod_{n \ge 0} (1 - (-q)^{n+1}) = f_2^3 / (f_1 f_4)$. -/
theorem tprod_one_sub_neg_X_pow_eq_fSeries_two_cube_mul_inv (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    (∏' n : ℕ, (1 - (-PowerSeries.X : R⟦X⟧) ^ (n + 1))) =
      fSeries R 2 (NeZero.ne 2) ^ 3 * (↑(isUnit_fSeries R 1 one_ne_zero).unit⁻¹ : R⟦X⟧) *
        (↑(isUnit_fSeries R 4 (NeZero.ne 4)).unit⁻¹ : R⟦X⟧) := by
  rw [PowerSeries.tprod_one_sub_neg_X_pow, ← PowerSeries.signedPentagonalSeries_def,
    signedPentagonalSeries_eq_fSeries_two_cube_mul_inv]

/-! ### Gauss's identity and its $q \mapsto q^2$ dilation -/

private lemma summable_neg_one_pow_smul_X_pow_succ_sq (R : Type*) [CommRing R]
    [TopologicalSpace R] :
    Summable fun n : ℕ ↦ ((-1 : R) ^ (n + 1)) • (X : R⟦X⟧) ^ (n + 1) ^ 2 := by
  by_cases hnt : Nontrivial R
  · refine PowerSeries.WithPiTopology.summable_of_tendsto_order_atTop_nhds_top R ?_
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun k ↦
      Filter.eventually_atTop.mpr ⟨k, fun n hn ↦ ?_⟩
    rw [PowerSeries.smul_eq_C_mul]
    have hlt : (k : ℕ∞) < ((X : R⟦X⟧) ^ (n + 1) ^ 2).order := by
      rw [PowerSeries.order_X_pow]
      norm_cast
      nlinarith
    exact hlt.trans_le ((le_add_of_nonneg_left zero_le).trans (PowerSeries.le_order_mul _ _))
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
    exact (summable_zero : Summable (0 : ℕ → R⟦X⟧)).congr fun n ↦ Subsingleton.elim _ _

private lemma neg_one_pow_sq_nat (R : Type*) [CommRing R] (m : ℕ) :
    (-1 : R) ^ (m ^ 2) = (-1 : R) ^ m := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : Even ((k + k) ^ 2) := ⟨2 * k ^ 2, by ring⟩
    have h2 : Even (k + k) := ⟨k, rfl⟩
    rw [h1.neg_one_pow, h2.neg_one_pow]
  · have h1 : Odd ((2 * k + 1) ^ 2) := ⟨2 * k ^ 2 + 2 * k, by ring⟩
    have h2 : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [h1.neg_one_pow, h2.neg_one_pow]

/-- Denominator-free Gauss identity: $f_1^2 = \varphi(-q) f_2$. -/
theorem fSeries_one_sq_eq_rescale_neg_one_phi_mul_fSeries_two (R : Type*) [CommRing R] :
    fSeries R 1 one_ne_zero ^ 2 =
      PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R) * fSeries R 2 (NeZero.ne 2) := by
  rw [fSeries_one, fSeries_def R 2 (NeZero.ne 2)]
  exact PowerSeries.pentagonalSeries_sq_eq_rescale_neg_one_ramanujanPhi_mul_expand_two R

private lemma fSeries_one_sq_mul_inv_fSeries_two_eq_rescale_neg_one_phi (R : Type*) [CommRing R] :
    fSeries R 1 one_ne_zero ^ 2 * (↑(isUnit_fSeries R 2 (NeZero.ne 2)).unit⁻¹ : R⟦X⟧) =
      PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R) := by
  let u : R⟦X⟧ˣ := (isUnit_fSeries R 2 (NeZero.ne 2)).unit
  have hu : (u : R⟦X⟧) = fSeries R 2 (NeZero.ne 2) :=
    (isUnit_fSeries R 2 (NeZero.ne 2)).unit_spec
  rw [fSeries_one_sq_eq_rescale_neg_one_phi_mul_fSeries_two, mul_assoc]
  nth_rw 1 [← hu]
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

/-- Bilateral series form of Gauss's identity:
$f_1^2 / f_2 = \sum_{n \in \mathbb{Z}} (-1)^n q^{n^2}$. -/
theorem fSeries_one_sq_mul_inv_fSeries_two_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    fSeries R 1 one_ne_zero ^ 2 * (↑(isUnit_fSeries R 2 (NeZero.ne 2)).unit⁻¹ : R⟦X⟧) =
      ∑' n : ℤ, n.negOnePow • (X : R⟦X⟧) ^ n.natAbs ^ 2 := by
  rw [fSeries_one_sq_mul_inv_fSeries_two_eq_rescale_neg_one_phi]
  exact (PowerSeries.hasSum_rescale_neg_one_ramanujanPhi (R := R)).tsum_eq.symm

private lemma rescale_neg_one_ramanujanPhi_eq_one_add_two_tsum (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R) =
      1 + (2 : ℕ) • ∑' n : ℕ, ((-1 : R) ^ (n + 1)) • (X : R⟦X⟧) ^ (n + 1) ^ 2 := by
  have hg := summable_neg_one_pow_smul_X_pow_succ_sq R
  ext k
  have hck : HasSum
      (fun n : ℕ ↦ PowerSeries.coeff k (((-1 : R) ^ (n + 1)) • (X : R⟦X⟧) ^ (n + 1) ^ 2))
      (PowerSeries.coeff k
        (∑' n : ℕ, ((-1 : R) ^ (n + 1)) • (X : R⟦X⟧) ^ (n + 1) ^ 2)) :=
    hg.hasSum.map (PowerSeries.coeff (R := R) k).toAddMonoidHom
      (PowerSeries.WithPiTopology.continuous_coeff R k)
  have hfin : HasSum
      (fun n : ℕ ↦ PowerSeries.coeff k (((-1 : R) ^ (n + 1)) • (X : R⟦X⟧) ^ (n + 1) ^ 2))
      (∑ n ∈ Finset.range k,
        PowerSeries.coeff k (((-1 : R) ^ (n + 1)) • (X : R⟦X⟧) ^ (n + 1) ^ 2)) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    rw [map_smul, PowerSeries.coeff_X_pow]
    have hne : k ≠ (n + 1) ^ 2 := by nlinarith
    simp [hne]
  have hcoeff_tsum :
      PowerSeries.coeff k (∑' n : ℕ, ((-1 : R) ^ (n + 1)) • (X : R⟦X⟧) ^ (n + 1) ^ 2) =
        ∑ n ∈ Finset.range k,
          if k = (n + 1) ^ 2 then (-1 : R) ^ (n + 1) else 0 := by
    rw [hck.unique hfin]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, PowerSeries.coeff_X_pow, smul_eq_mul]
    split_ifs <;> simp
  rw [PowerSeries.coeff_rescale, map_add, map_nsmul, hcoeff_tsum, PowerSeries.coeff_one]
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · simp only [hk0, ↓reduceIte, zero_add]
    by_cases hsq : Nat.sqrt k ^ 2 = k
    · set m := Nat.sqrt k
      have hm0 : m ≠ 0 := fun h ↦ hk0 (by rw [← hsq, h]; norm_num)
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hmk : m ≤ k := by rw [← hsq]; exact Nat.le_self_pow two_ne_zero m
      have hn0_lt : m - 1 < k := by omega
      have hsum :
          (∑ n ∈ Finset.range k, if k = (n + 1) ^ 2 then (-1 : R) ^ (n + 1) else 0) =
            (-1 : R) ^ m := by
        rw [Finset.sum_eq_single (m - 1)]
        · rw [Nat.sub_add_cancel hm_pos, hsq, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · intro n _ hne
          have hneq : k ≠ (n + 1) ^ 2 := fun h ↦ by
            have hpow : (m : ℕ) ^ 2 = (n + 1) ^ 2 := hsq.trans h
            have hmn : m = n + 1 := Nat.pow_left_injective two_ne_zero hpow
            exact hne (by omega)
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hneq
        · intro hnot
          exact absurd (Finset.mem_range.mpr hn0_lt) hnot
      rw [hsum, ← hsq, PowerSeries.coeff_ramanujanPhi_sq R hm0, neg_one_pow_sq_nat, nsmul_eq_mul,
        mul_comm, Nat.cast_ofNat]
    · have hsum :
          (∑ n ∈ Finset.range k, if k = (n + 1) ^ 2 then (-1 : R) ^ (n + 1) else 0) = 0 := by
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        have hneq : k ≠ (n + 1) ^ 2 := fun h ↦ by
          apply hsq
          rw [h, show (n + 1) ^ 2 = (n + 1) * (n + 1) from sq (n + 1), Nat.sqrt_eq, sq]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hneq
      have hnotsq : ¬ IsSquare k := fun ⟨m, hm⟩ ↦ hsq (by rw [hm, Nat.sqrt_eq, sq])
      rw [hsum, smul_zero, PowerSeries.coeff_ramanujanPhi_eq_zero R hnotsq, mul_zero]

/-- One-sided form of Gauss's identity:
$f_1^2 / f_2 = 1 + 2 \sum_{n \ge 0} (-1)^{n+1} q^{(n+1)^2}$. -/
theorem fSeries_one_sq_mul_inv_fSeries_two_eq_one_add_two_tsum (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    fSeries R 1 one_ne_zero ^ 2 * (↑(isUnit_fSeries R 2 (NeZero.ne 2)).unit⁻¹ : R⟦X⟧) =
      1 + (2 : ℕ) • ∑' n : ℕ, ((-1 : R) ^ (n + 1)) • (X : R⟦X⟧) ^ (n + 1) ^ 2 := by
  rw [fSeries_one_sq_mul_inv_fSeries_two_eq_rescale_neg_one_phi,
    rescale_neg_one_ramanujanPhi_eq_one_add_two_tsum]

/-- Denominator-free $q \mapsto q^2$ dilation of Gauss's identity:
$f_2^2 = \varphi(-q^2) f_4$. -/
theorem fSeries_two_sq_eq_expand_two_phi_mul_fSeries_four (R : Type*) [CommRing R] :
    fSeries R 2 (NeZero.ne 2) ^ 2 =
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R)) *
        fSeries R 4 (NeZero.ne 4) := by
  rw [fSeries_def R 2 (NeZero.ne 2), fSeries_def R 4 (NeZero.ne 4)]
  exact PowerSeries.expand_two_pentagonalSeries_sq_eq_expand_two_phi_mul_expand_four R

/-- One-sided $q \mapsto q^2$ dilation of Gauss's identity:
$f_2^2 / f_4 = 1 + 2 \sum_{n \ge 0} (-1)^{n+1} q^{2 (n+1)^2}$. -/
theorem fSeries_two_sq_mul_inv_fSeries_four_eq_one_add_two_tsum (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    fSeries R 2 (NeZero.ne 2) ^ 2 * (↑(isUnit_fSeries R 4 (NeZero.ne 4)).unit⁻¹ : R⟦X⟧) =
      1 + (2 : ℕ) • ∑' n : ℕ, ((-1 : R) ^ (n + 1)) • (X : R⟦X⟧) ^ (2 * (n + 1) ^ 2) := by
  let u : R⟦X⟧ˣ := (isUnit_fSeries R 4 (NeZero.ne 4)).unit
  have hu : (u : R⟦X⟧) = fSeries R 4 (NeZero.ne 4) :=
    (isUnit_fSeries R 4 (NeZero.ne 4)).unit_spec
  have hquot :
      fSeries R 2 (NeZero.ne 2) ^ 2 * (↑u⁻¹ : R⟦X⟧) =
        PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R)) := by
    rw [fSeries_two_sq_eq_expand_two_phi_mul_fSeries_four, mul_assoc, ← hu, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, mul_one]
  rw [hquot, rescale_neg_one_ramanujanPhi_eq_one_add_two_tsum, map_add, map_one, map_nsmul,
    PowerSeries.expand_tsum (summable_neg_one_pow_smul_X_pow_succ_sq R)]
  congr 2
  refine tsum_congr fun n ↦ ?_
  rw [map_smul, map_pow, PowerSeries.expand_X, ← pow_mul]

/-! ### Freshman's Dream congruences and arithmetic progression congruences -/

/-- Prime-power Freshman's Dream congruence:
$f_l^{p^k} \equiv f_{l p}^{p^{k-1}} \pmod{p^k}$ for prime $p$, $k \ge 1$, and $l \ne 0$. -/
theorem fSeries_pow_prime_pow_mod {p k l : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hl : l ≠ 0) :
    PowerSeries.map (Int.castRingHom (ZMod (p ^ k))) (fSeries ℤ l hl ^ p ^ k) =
      PowerSeries.map (Int.castRingHom (ZMod (p ^ k)))
        (fSeries ℤ (l * p) (mul_ne_zero hl hp.ne_zero) ^ p ^ (k - 1)) := by
  rw [fSeries_def ℤ l hl, fSeries_def ℤ (l * p) (mul_ne_zero hl hp.ne_zero)]
  exact PowerSeries.expand_pentagonalSeries_pow_prime_pow_mod hp hk hl

/-- Iterated prime-power Freshman's Dream congruence:
$f_l^{p^k m} \equiv f_{l p^s}^{p^{k-s} m} \pmod{p^{k-s+1}}$ for prime $p$, $l \ne 0$, and $s \le k$.
-/
theorem fSeries_pow_prime_pow_mul_mod {p k l s : ℕ} (m : ℕ) (hp : p.Prime) (hl : l ≠ 0)
    (hsk : s ≤ k) :
    PowerSeries.map (Int.castRingHom (ZMod (p ^ (k - s + 1)))) (fSeries ℤ l hl ^ (p ^ k * m)) =
      PowerSeries.map (Int.castRingHom (ZMod (p ^ (k - s + 1))))
        (fSeries ℤ (l * p ^ s) (mul_ne_zero hl (pow_ne_zero s hp.ne_zero)) ^
          (p ^ (k - s) * m)) := by
  rw [fSeries_def ℤ l hl, fSeries_def ℤ (l * p ^ s) (mul_ne_zero hl (pow_ne_zero s hp.ne_zero))]
  exact PowerSeries.expand_pentagonalSeries_pow_prime_pow_mul_mod m hp hl hsk

/-- General arithmetic-progression congruence for $T_{\ell, p^\alpha m}$:
$p^{\alpha - s + 1} \mid T_{\ell, p^\alpha m}(p^s n + r)$ for $1 \le r \le p^s - 1$, $s \le \alpha$,
$\ell > 0$, and $p$ prime. -/
theorem regularTupleCount_prime_pow_dvd {p ℓ m α s : ℕ} (hp : p.Prime) (hℓ : 0 < ℓ)
    (hsα : s ≤ α) (n : ℕ) {r : ℕ} (hr1 : 1 ≤ r) (hrp : r ≤ p ^ s - 1) :
    p ^ (α - s + 1) ∣ regularTupleCount ℓ (p ^ α * m) (p ^ s * n + r) := by
  let q : ℕ := p ^ (α - s + 1)
  let φ : ℤ →+* ZMod q := Int.castRingHom (ZMod q)
  have hps : p ^ s ≠ 0 := pow_ne_zero s hp.ne_zero
  have hgf := congrArg (PowerSeries.map φ) (regularTupleSeries_mul_fSeries_pow ℤ hℓ.ne' (p ^ α * m))
  rw [map_mul, ← fSeries_one (h1 := one_ne_zero) ℤ] at hgf
  have h1 := fSeries_pow_prime_pow_mul_mod m hp one_ne_zero hsα
  have hℓm := fSeries_pow_prime_pow_mul_mod m hp hℓ.ne' hsα
  change PowerSeries.map φ (fSeries ℤ 1 one_ne_zero ^ (p ^ α * m)) =
      PowerSeries.map φ (fSeries ℤ (1 * p ^ s) (mul_ne_zero one_ne_zero hps) ^ (p ^ (α - s) * m))
    at h1
  change PowerSeries.map φ (fSeries ℤ ℓ hℓ.ne' ^ (p ^ α * m)) =
      PowerSeries.map φ (fSeries ℤ (ℓ * p ^ s) (mul_ne_zero hℓ.ne' hps) ^ (p ^ (α - s) * m))
    at hℓm
  rw [h1, hℓm] at hgf
  simp only [map_pow, map_regularTupleSeries, map_fSeries] at hgf
  rw [fSeries_congr (ZMod q) (mul_ne_zero one_ne_zero hps) (mul_ne_zero hps one_ne_zero)
      (mul_comm 1 (p ^ s)),
    fSeries_congr (ZMod q) (mul_ne_zero hℓ.ne' hps) (mul_ne_zero hps hℓ.ne')
      (mul_comm ℓ (p ^ s)),
    ← expand_fSeries (ZMod q) hps one_ne_zero, ← expand_fSeries (ZMod q) hps hℓ.ne'] at hgf
  let u : (ZMod q)⟦X⟧ˣ := (isUnit_fSeries (ZMod q) 1 one_ne_zero).unit
  have hu : (u : (ZMod q)⟦X⟧) = fSeries (ZMod q) 1 one_ne_zero :=
    (isUnit_fSeries (ZMod q) 1 one_ne_zero).unit_spec
  let e : ℕ := p ^ (α - s) * m
  have hmul := congrArg (· * PowerSeries.expand (p ^ s) hps ((↑u⁻¹ : (ZMod q)⟦X⟧) ^ e)) hgf
  have hcancel :
      PowerSeries.expand (p ^ s) hps (fSeries (ZMod q) 1 one_ne_zero) ^ e *
          PowerSeries.expand (p ^ s) hps ((↑u⁻¹ : (ZMod q)⟦X⟧) ^ e) = 1 := by
    rw [← map_pow, ← map_mul, ← hu, ← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_pow, map_one]
  rw [mul_assoc, hcancel, mul_one, ← map_pow, ← map_mul] at hmul
  have hcoeff := congrArg (PowerSeries.coeff (p ^ s * n + r)) hmul
  have hndvd : ¬ p ^ s ∣ p ^ s * n + r := by
    intro hd
    have hdr : p ^ s ∣ r := (Nat.dvd_add_right ⟨n, rfl⟩).mp hd
    have hle : p ^ s ≤ r := Nat.le_of_dvd hr1 hdr
    omega
  rw [coeff_regularTupleSeries, PowerSeries.coeff_expand_of_not_dvd (p ^ s) hps _ hndvd] at hcoeff
  exact (ZMod.natCast_eq_zero_iff (regularTupleCount ℓ (p ^ α * m) (p ^ s * n + r)) q).mp hcoeff

private lemma weightedPartitionSeries_const_one_mul_pentagonal (R : Type*) [CommRing R] :
    PowerSeries.weightedPartitionSeries R (fun _ ↦ 1) * PowerSeries.pentagonalSeries R = 1 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have h1 := PowerSeries.hasProd_weightedPartitionSeries (R := R) (fun _ ↦ 1)
  have h2 := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R
  have hprod := h1.mul h2
  have hsimp :
      (fun m : ℕ ↦
        ((((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^ (1 : ℕ) : R⟦X⟧ˣ) :
            R⟦X⟧) *
          (1 - (X : R⟦X⟧) ^ (m + 1)))) =
      fun _ : ℕ ↦ (1 : R⟦X⟧) := by
    funext m
    rw [pow_one, ← PowerSeries.val_oneSubXPowUnit (m + 1) m.succ_ne_zero, ← Units.val_mul,
      inv_mul_cancel, Units.val_one]
  rw [hsimp] at hprod
  exact hprod.unique hasProd_one

private lemma regularTupleSeries_zero_eq_weightedPartitionSeries_const_one_pow (R : Type*)
    [CommRing R] (k : ℕ) :
    regularTupleSeries R 0 k = PowerSeries.weightedPartitionSeries R (fun _ ↦ 1) ^ k := by
  have hpow : ∀ j : ℕ,
      PowerSeries.weightedPartitionSeries R (fun _ ↦ j) =
        PowerSeries.weightedPartitionSeries R (fun _ ↦ 1) ^ j := by
    intro j
    induction j with
    | zero =>
      ext n
      rw [PowerSeries.coeff_weightedPartitionSeries, Combinatorics.weightedPartitionCount_zero_fun,
        pow_zero, PowerSeries.coeff_one]
      split_ifs <;> simp
    | succ j ih =>
      rw [pow_succ, ← ih, ← PowerSeries.weightedPartitionSeries_add]
  rw [← hpow k, regularTupleSeries_eq_weightedPartitionSeries]
  ext n
  rw [PowerSeries.coeff_weightedPartitionSeries, PowerSeries.coeff_weightedPartitionSeries]
  congr 1
  refine Combinatorics.weightedPartitionCount_congr fun m hm1 _ ↦ ?_
  have hnd : ¬ 0 ∣ m := by rw [zero_dvd_iff]; omega
  exact ite_eq_left hnd

/-- Prime congruence for $T_{\ell, p}(pn + r)$: $p \mid T_{\ell, p}(p n + r)$ for every prime
$p$, every $\ell \in \mathbb{N}$, and $1 \le r \le p - 1$. -/
theorem regularTupleCount_prime_dvd {p : ℕ} (ℓ : ℕ) (hp : p.Prime) (n : ℕ) {r : ℕ}
    (hr1 : 1 ≤ r) (hrp : r ≤ p - 1) :
    p ∣ regularTupleCount ℓ p (p * n + r) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · have hgf0 :
        regularTupleSeries ℤ 0 p * fSeries ℤ 1 one_ne_zero ^ p = 1 := by
      rw [regularTupleSeries_zero_eq_weightedPartitionSeries_const_one_pow,
        fSeries_one ℤ (h1 := one_ne_zero), ← mul_pow,
        weightedPartitionSeries_const_one_mul_pentagonal, one_pow]
    let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
    have hgf := congrArg (PowerSeries.map φ) hgf0
    rw [map_mul, map_one] at hgf
    have hpmod := PowerSeries.expand_pentagonalSeries_pow_prime_mod hp one_ne_zero
    rw [← fSeries_def ℤ (1 * p) (mul_ne_zero one_ne_zero hp.ne_zero),
      PowerSeries.expand_one_apply, ← fSeries_one ℤ (h1 := one_ne_zero)] at hpmod
    change PowerSeries.map φ (fSeries ℤ 1 one_ne_zero ^ p) =
      PowerSeries.map φ (fSeries ℤ (1 * p) (mul_ne_zero one_ne_zero hp.ne_zero)) at hpmod
    rw [hpmod, map_regularTupleSeries, map_fSeries,
      fSeries_congr (ZMod p) (mul_ne_zero one_ne_zero hp.ne_zero)
        (mul_ne_zero hp.ne_zero one_ne_zero) (mul_comm 1 p),
      ← expand_fSeries (ZMod p) hp.ne_zero one_ne_zero] at hgf
    let u : (ZMod p)⟦X⟧ˣ := (isUnit_fSeries (ZMod p) 1 one_ne_zero).unit
    have hu : (u : (ZMod p)⟦X⟧) = fSeries (ZMod p) 1 one_ne_zero :=
      (isUnit_fSeries (ZMod p) 1 one_ne_zero).unit_spec
    have hmul := congrArg (· * PowerSeries.expand p hp.ne_zero (↑u⁻¹ : (ZMod p)⟦X⟧)) hgf
    have hcancel :
        PowerSeries.expand p hp.ne_zero (fSeries (ZMod p) 1 one_ne_zero) *
            PowerSeries.expand p hp.ne_zero (↑u⁻¹ : (ZMod p)⟦X⟧) = 1 := by
      rw [← map_mul, ← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
    rw [mul_assoc, hcancel, mul_one, one_mul] at hmul
    have hcoeff := congrArg (PowerSeries.coeff (p * n + r)) hmul
    have hndvd : ¬ p ∣ p * n + r := by
      intro hd
      have hdr : p ∣ r := (Nat.dvd_add_right ⟨n, rfl⟩).mp hd
      have hle : p ≤ r := Nat.le_of_dvd hr1 hdr
      omega
    rw [coeff_regularTupleSeries, PowerSeries.coeff_expand_of_not_dvd p hp.ne_zero _ hndvd]
      at hcoeff
    exact (ZMod.natCast_eq_zero_iff (regularTupleCount 0 p (p * n + r)) p).mp hcoeff
  · simpa using regularTupleCount_prime_pow_dvd (m := 1) (α := 1) (s := 1) hp hℓ le_rfl n
      hr1 (by simpa only [pow_one] using hrp)

/-- Divisibility of $T_{\ell, p}(m)$ by prime $p$ whenever $p \nmid m$. -/
theorem regularTupleCount_prime_dvd_of_not_dvd {p ℓ m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) :
    p ∣ regularTupleCount ℓ p m := by
  have hdiv : p * (m / p) + m % p = m := Nat.div_add_mod m p
  have hr1 : 1 ≤ m % p := Nat.pos_of_ne_zero fun h0 ↦ hm (Nat.dvd_of_mod_eq_zero h0)
  have hrp : m % p ≤ p - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt m hp.pos)
  rw [← hdiv]
  exact regularTupleCount_prime_dvd ℓ hp (m / p) hr1 hrp

/-! ### Parity characterization for $T_2(n)$ -/

/-- Modulo-$2$ congruence $\sum_{n \ge 0} T_2(n) q^n \equiv f_1^3 \pmod{2}$. -/
theorem triRegularSeries_two_mod_two :
    PowerSeries.map (Int.castRingHom (ZMod 2)) (triRegularSeries ℤ 2) =
      PowerSeries.map (Int.castRingHom (ZMod 2)) (fSeries ℤ 1 one_ne_zero ^ 3) := by
  let φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  have hgf := congrArg (PowerSeries.map φ) (triRegularSeries_mul_fSeries_cube ℤ (NeZero.ne 2))
  rw [map_mul, ← fSeries_one ℤ (h1 := one_ne_zero), map_pow, map_pow, map_fSeries,
    map_fSeries] at hgf
  have hmod := PowerSeries.expand_pentagonalSeries_pow_prime_mod Nat.prime_two one_ne_zero
  rw [← fSeries_def ℤ (1 * 2) (mul_ne_zero one_ne_zero (NeZero.ne 2)),
    PowerSeries.expand_one_apply, ← fSeries_one ℤ (h1 := one_ne_zero), map_pow, map_fSeries,
    map_fSeries,
    fSeries_congr (ZMod 2) (mul_ne_zero one_ne_zero (NeZero.ne 2)) (NeZero.ne 2) (one_mul 2)]
    at hmod
  rw [← hmod, ← pow_mul, show 2 * 3 = 3 + 3 by rfl, pow_add] at hgf
  have hunit : IsUnit (fSeries (ZMod 2) 1 one_ne_zero ^ 3) :=
    (isUnit_fSeries (ZMod 2) 1 one_ne_zero).pow 3
  rw [map_pow, map_fSeries]
  exact hunit.mul_right_cancel hgf

/-- At a triangular number $m(m+1)/2$, $T_2(m(m+1)/2)$ is odd. -/
theorem triRegularCount_two_mod_two_of_tri (m : ℕ) :
    triRegularCount 2 (m * (m + 1) / 2) % 2 = 1 := by
  have hcoeff := congrArg (PowerSeries.coeff (m * (m + 1) / 2)) triRegularSeries_two_mod_two
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_triRegularSeries,
    ← PowerSeries.coeff_map, map_pow, map_fSeries, fSeries_one_cube_eq_jacobiCubeSeries,
    PowerSeries.coeff_jacobiCubeSeries_tri] at hcoeff
  have hrhs : (-1 : ZMod 2) ^ m * (2 * m + 1 : ZMod 2) = 1 := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    have hm1 : (-1 : ZMod 2) = 1 := by decide
    rw [hm1, h2, zero_mul, zero_add, one_pow, one_mul]
  rw [hrhs] at hcoeff
  have hval := congrArg ZMod.val hcoeff
  simpa [ZMod.val_natCast, ZMod.val_one] using hval

/-- At any non-triangular number $n$, $T_2(n)$ is even. -/
theorem triRegularCount_two_mod_two_of_not_tri {n : ℕ} (hn : ∀ m : ℕ, m * (m + 1) / 2 ≠ n) :
    triRegularCount 2 n % 2 = 0 := by
  have hcoeff := congrArg (PowerSeries.coeff n) triRegularSeries_two_mod_two
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_triRegularSeries,
    ← PowerSeries.coeff_map, map_pow, map_fSeries, fSeries_one_cube_eq_jacobiCubeSeries,
    PowerSeries.coeff_jacobiCubeSeries_eq_zero (ZMod 2) hn] at hcoeff
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff (triRegularCount 2 n) 2).mp hcoeff)

/-- Parity characterization: $T_2(n) \bmod 2 = 1$ if and only if $n$ is triangular. -/
theorem triRegularCount_two_mod_two_iff (n : ℕ) :
    triRegularCount 2 n % 2 = 1 ↔ ∃ m : ℕ, n = m * (m + 1) / 2 := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have hev := triRegularCount_two_mod_two_of_not_tri (fun m ↦ (hnot m).symm)
    omega
  · rintro ⟨m, rfl⟩
    exact triRegularCount_two_mod_two_of_tri m

/-- Oddness characterization: `Odd (triRegularCount 2 n)` if and only if $n$ is triangular. -/
theorem odd_triRegularCount_two_iff (n : ℕ) :
    Odd (triRegularCount 2 n) ↔ ∃ m : ℕ, n = m * (m + 1) / 2 :=
  Nat.odd_iff.trans (triRegularCount_two_mod_two_iff n)

end Papers.arxiv_2503_12583
