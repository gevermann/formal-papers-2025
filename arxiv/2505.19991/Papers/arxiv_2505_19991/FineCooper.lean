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

public import Papers.arxiv_2505_19991.QuintupleFoundations

/-!
# Fine's Identity and Cooper's Identity in Formal Power Series

This module proves Fine's identity and Cooper's identity in `R⟦X⟧` over any commutative ring `R`
for `arXiv:2505.19991v1` ("From crank to congruences" by T. Amdeberhan and M. Merca), proved in
Lean with standard Lean axioms:

1. **Fine's sparse pentagonal series & Fine's Identity**: `fineSeries R`,
   `pentagonalSeries_pow_five_eq_mul_fineSeries`,
   `pentagonalSeries_cube_eq_tprod_sq_mul_fineSeries`, and `coeff_mul_fineSeries`.
2. **Cooper's sparse quadratic theta series & Cooper's Identity**: `cooperExp`,
   `cooperSeries R`, `expand_two_pentagonalSeries_pow_five_eq_mul_cooperSeries`, and
   `coeff_mul_cooperSeries`.

## Main declarations

* `Papers.arxiv_2505_19991.fineSeries`,
  `Papers.arxiv_2505_19991.pentagonalSeries_pow_five_eq_mul_fineSeries`,
  `Papers.arxiv_2505_19991.pentagonalSeries_cube_eq_tprod_sq_mul_fineSeries`,
  `Papers.arxiv_2505_19991.coeff_mul_fineSeries`.
* `Papers.arxiv_2505_19991.cooperExp`, `Papers.arxiv_2505_19991.cooperSeries`,
  `Papers.arxiv_2505_19991.expand_two_pentagonalSeries_pow_five_eq_mul_cooperSeries`,
  `Papers.arxiv_2505_19991.coeff_mul_cooperSeries`.

## Source correspondence

* Section 4 (`main.tex` lines 509--515) and Section 7.4 (`main.tex` lines 971--972): Fine's
  identity `pentagonalSeries_pow_five_eq_mul_fineSeries`,
  `pentagonalSeries_cube_eq_tprod_sq_mul_fineSeries`, and `coeff_mul_fineSeries`.
* Section 7.4 (`main.tex` lines 937--939): Cooper's identity
  `expand_two_pentagonalSeries_pow_five_eq_mul_cooperSeries` and `coeff_mul_cooperSeries`.
-/

@[expose] public section

namespace Papers.arxiv_2505_19991

open QAnalogue
open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Fine's Identity and Sparse Pentagonal Series -/

section FineIdentity

private lemma negOnePow_three_sq_add_two (k : ℤ) :
    (-1 : ℤ) ^ (3 * k ^ 2 + 2 * k).toNat = (k.negOnePow : ℤ) := by
  rw [← Int.coe_negOnePow_natCast, Int.toNat_of_nonneg (three_sq_add_two_nonneg k)]
  congr 1; rw [Int.negOnePow_eq_iff]
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · exact ⟨6 * m ^ 2 + m, by ring⟩
  · exact ⟨6 * m ^ 2 + 7 * m + 2, by ring⟩

private lemma tprod_one_sub_mul_pow_shift {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (c : R⟦X⟧) {q : R⟦X⟧} (hq : PowerSeries.constantCoeff q = 0) :
    (∏' n : ℕ, (1 - c * q ^ n)) = (1 - c) * ∏' n : ℕ, (1 - (c * q) * q ^ n) := by
  have hXq := PowerSeries.X_dvd_iff.mpr hq
  rw [(PowerSeries.hasProd_one_sub_mul_pow c hq).tprod_eq,
    (PowerSeries.hasProd_one_sub_mul_pow (c * q) hq).tprod_eq]
  ext k
  have hd1 : PowerSeries.X ^ (k + 1) ∣
      (PowerSeries.mk fun n ↦ PowerSeries.coeff n (∏ i ∈ Finset.range (n + 1), (1 - c * q ^ i))) -
        ∏ i ∈ Finset.range (k + 2), (1 - c * q ^ i) := by
    rw [PowerSeries.X_pow_dvd_iff]; intro e he; rw [map_sub, PowerSeries.coeff_mk, sub_eq_zero]
    refine (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (by omega : e + 1 ≤ k + 2)) fun i hi ↦ ?_).symm
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi; rw [sub_sub_cancel_left]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega)).trans
      (pow_dvd_pow_of_dvd hXq i)) c)
  have hd2 : PowerSeries.X ^ (k + 1) ∣
      (PowerSeries.mk fun n ↦
          PowerSeries.coeff n (∏ i ∈ Finset.range (n + 1), (1 - (c * q) * q ^ i))) -
        ∏ i ∈ Finset.range (k + 1), (1 - (c * q) * q ^ i) := by
    rw [PowerSeries.X_pow_dvd_iff]; intro e he; rw [map_sub, PowerSeries.coeff_mk, sub_eq_zero]
    refine (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (by omega : e + 1 ≤ k + 1)) fun i hi ↦ ?_).symm
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi; rw [sub_sub_cancel_left]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega)).trans
      (pow_dvd_pow_of_dvd hXq i)) (c * q))
  rw [coeff_eq_of_X_pow_dvd_sub hd1,
    coeff_eq_of_X_pow_dvd_sub (show PowerSeries.X ^ (k + 1) ∣
      (1 - c) * (PowerSeries.mk fun n ↦
          PowerSeries.coeff n (∏ i ∈ Finset.range (n + 1), (1 - (c * q) * q ^ i))) -
        (1 - c) * ∏ i ∈ Finset.range (k + 1), (1 - (c * q) * q ^ i) by
      rw [← mul_sub]; exact dvd_mul_of_dvd_right hd2 _)]
  rw [Finset.prod_range_succ', pow_zero, mul_one, mul_comm _ (1 - c)]
  congr 2; refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [pow_succ', mul_assoc]

private lemma map_tprod_one_sub_mul_pow {A B : Type*} [CommRing A] [CommRing B]
    [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B] [T2Space B]
    (φ : A →+* B) (c : A⟦X⟧) {q : A⟦X⟧} (hq : PowerSeries.constantCoeff q = 0) :
    PowerSeries.map φ (∏' n : ℕ, (1 - c * q ^ n)) =
      ∏' n : ℕ, (1 - PowerSeries.map φ c * (PowerSeries.map φ q) ^ n) := by
  have hqB : PowerSeries.constantCoeff (PowerSeries.map φ q) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hq, map_zero]
  rw [(PowerSeries.hasProd_one_sub_mul_pow c hq).tprod_eq,
    (PowerSeries.hasProd_one_sub_mul_pow (PowerSeries.map φ c) hqB).tprod_eq]
  ext d; rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    ← PowerSeries.coeff_map]
  simp only [map_prod, map_sub, map_one, map_mul, map_pow]

private lemma one_sub_X_mul_polyDiffQuot (A B : ℕ) :
    (1 - Polynomial.X : Polynomial ℤ) *
        (∑ j ∈ Finset.range B, Polynomial.X ^ j - ∑ j ∈ Finset.range A, Polynomial.X ^ j) =
      Polynomial.X ^ A - Polynomial.X ^ B := by
  rw [mul_sub, mul_comm (1 - Polynomial.X), geom_sum_mul_neg,
    mul_comm (1 - Polynomial.X), geom_sum_mul_neg]; ring

private lemma one_sub_poly_X_ne_zero : (1 - Polynomial.X : Polynomial ℤ) ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval 0) h
  simp at this

/-- **Fine's sparse pentagonal series** $\sum_{n \in \mathbb{Z}} (1 - 6n) X^{n(3n-1)/2}$ in `R⟦X⟧`.
-/
noncomputable def fineSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk (Function.extend pentagonal (fun n : ℤ ↦ ((1 - 6 * n : ℤ) : R)) 0)

/-- Unfolding lemma for `fineSeries`. -/
lemma fineSeries_def (R : Type*) [CommRing R] :
    fineSeries R =
      PowerSeries.mk (Function.extend pentagonal (fun n : ℤ ↦ ((1 - 6 * n : ℤ) : R)) 0) := rfl

@[simp, grind =] theorem coeff_fineSeries_pentagonal (R : Type*) [CommRing R] (n : ℤ) :
    PowerSeries.coeff (pentagonal n) (fineSeries R) = ((1 - 6 * n : ℤ) : R) := by
  rw [fineSeries, PowerSeries.coeff_mk, pentagonal_injective.extend_apply]

theorem coeff_fineSeries_eq_zero (R : Type*) [CommRing R] {m : ℕ}
    (hm : m ∉ Set.range pentagonal) :
    PowerSeries.coeff m (fineSeries R) = 0 := by
  rw [fineSeries, PowerSeries.coeff_mk, Function.extend_apply' _ _ _ hm]; rfl

@[simp, grind =] theorem constantCoeff_fineSeries (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (fineSeries R) = 1 := by
  have h0 : pentagonal 0 = 0 := by rw [pentagonal_def]; decide
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← h0, coeff_fineSeries_pentagonal]
  norm_num

/-- `fineSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_fineSeries (R : Type*) [CommRing R] : IsUnit (fineSeries R) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

@[simp] theorem map_fineSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (fineSeries R) = fineSeries S := by
  ext m; rw [PowerSeries.coeff_map]
  by_cases hm : m ∈ Set.range pentagonal
  · obtain ⟨n, rfl⟩ := hm; simp [map_sub, map_one, map_mul, map_intCast, map_ofNat]
  · rw [coeff_fineSeries_eq_zero R hm, coeff_fineSeries_eq_zero S hm, map_zero]

/-- Bilateral `HasSum` expansion of `fineSeries R` in `PowerSeries.WithPiTopology`. -/
theorem hasSum_fineSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℤ ↦ (1 - 6 * n : ℤ) • (PowerSeries.X : R⟦X⟧) ^ pentagonal n)
      (fineSeries R) := by
  refine ((pentagonal_injective.hasSum_iff fun m hm ↦ ?_).mpr
    (fineSeries R).hasSum_of_monomials_self).congr_fun fun n ↦ ?_
  · simp [PowerSeries.monomial_eq_C_mul_X_pow, coeff_fineSeries_eq_zero R hm]
  · dsimp only [Function.comp_apply]
    rw [PowerSeries.monomial_eq_C_mul_X_pow, coeff_fineSeries_pentagonal, zsmul_eq_mul,
      PowerSeries.C_eq_algebraMap]; simp [PowerSeries.algebraMap_eq, map_ofNat]

/-- `tsum` representation of `fineSeries R` in `PowerSeries.WithPiTopology`. -/
theorem fineSeries_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    fineSeries R = ∑' n : ℤ, (1 - 6 * n : ℤ) • (PowerSeries.X : R⟦X⟧) ^ pentagonal n :=
  (hasSum_fineSeries R).tsum_eq.symm

/-- **Fine's Identity** (`main.tex` Section 7.4, Eq. (32.6) of Fine):
$(X; X)_\infty^5 = (X^2; X^2)_\infty^2 \cdot \mathrm{fineSeries}(R)$ in `R⟦X⟧`. -/
theorem pentagonalSeries_pow_five_eq_mul_fineSeries (R : Type*) [CommRing R] :
    PowerSeries.pentagonalSeries R ^ 5 =
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) ^ 2 * fineSeries R := by
  suffices hZ : PowerSeries.pentagonalSeries ℤ ^ 5 =
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) ^ 2 * fineSeries ℤ by
    have hm := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa only [map_pow, map_mul, PowerSeries.map_pentagonalSeries, PowerSeries.map_expand,
      map_fineSeries] using hm
  let : TopologicalSpace (Polynomial ℤ) := ⊥
  have : DiscreteTopology (Polynomial ℤ) := ⟨rfl⟩
  let : TopologicalSpace ℤ := ⊥; have : DiscreteTopology ℤ := ⟨rfl⟩
  set z : Polynomial ℤ := Polynomial.X
  set u : (Polynomial ℤ)⟦X⟧ := PowerSeries.C z
  set d : (Polynomial ℤ)⟦X⟧ := PowerSeries.X
  have hd : PowerSeries.constantCoeff d = 0 := PowerSeries.constantCoeff_X
  have hqp := tprod_quintuple_product (u := u) (d := d) (Or.inr hd)
  dsimp only at hqp
  set q : (Polynomial ℤ)⟦X⟧ := u ^ 2 * d
  have hq : PowerSeries.constantCoeff q = 0 := by simp [q, d]
  have hq2 : PowerSeries.constantCoeff (q ^ 2) = 0 := by simp [hq]
  rw [tprod_one_sub_mul_pow_shift u hq, show 1 - u = PowerSeries.C (1 - z) by simp [u]] at hqp
  set Q_div : (Polynomial ℤ)⟦X⟧ :=
    (∏' n : ℕ, (1 - q ^ (n + 1))) * (∏' n : ℕ, (1 - (u * q) * q ^ n)) *
      (∏' n : ℕ, (1 - (u * d) * q ^ n)) * (∏' n : ℕ, (1 - (u ^ 4 * d) * (q ^ 2) ^ n)) *
      (∏' n : ℕ, (1 - d * (q ^ 2) ^ n))
  have hLHS_rew : (∏' n : ℕ, (1 - q ^ (n + 1))) *
      (PowerSeries.C (1 - z) * ∏' n : ℕ, (1 - (u * q) * q ^ n)) *
      (∏' n : ℕ, (1 - (u * d) * q ^ n)) * (∏' n : ℕ, (1 - (u ^ 4 * d) * (q ^ 2) ^ n)) *
      (∏' n : ℕ, (1 - d * (q ^ 2) ^ n)) = PowerSeries.C (1 - z) * Q_div := by
    dsimp only [Q_div]; ring
  rw [hLHS_rew] at hqp
  let pq : ℤ → Polynomial ℤ := fun k ↦
    ∑ j ∈ Finset.range (3 * k ^ 2 - 4 * k + 1).toNat, z ^ j -
      ∑ j ∈ Finset.range (3 * k ^ 2 + 2 * k).toNat, z ^ j
  set S_div : (Polynomial ℤ)⟦X⟧ := PowerSeries.mk (Function.extend pentagonal pq 0)
  have hS_sum : HasSum (fun k : ℤ ↦ (u ^ (3 * k ^ 2 + 2 * k).toNat -
      u ^ (3 * k ^ 2 - 4 * k + 1).toNat) * d ^ pentagonal k)
      (PowerSeries.C (1 - z) * S_div) := by
    refine ((pentagonal_injective.hasSum_iff fun m hm ↦ ?_).mpr
      (PowerSeries.C (1 - z) * S_div).hasSum_of_monomials_self).congr_fun fun k ↦ ?_
    · rw [PowerSeries.monomial_eq_C_mul_X_pow, PowerSeries.coeff_C_mul]
      change PowerSeries.C ((1 - z) * PowerSeries.coeff m S_div) * PowerSeries.X ^ m = 0
      rw [show PowerSeries.coeff m S_div = 0 from by
        dsimp only [S_div]; rw [PowerSeries.coeff_mk, Function.extend_apply' _ _ _ hm]; rfl]
      simp
    · dsimp only [Function.comp_apply, u, d]
      rw [PowerSeries.monomial_eq_C_mul_X_pow, PowerSeries.coeff_C_mul]
      have hScoeff : PowerSeries.coeff (pentagonal k) S_div = pq k := by
        dsimp only [S_div]; rw [PowerSeries.coeff_mk, pentagonal_injective.extend_apply]
      rw [hScoeff, ← map_pow, ← map_pow, ← map_sub]
      congr 1; exact congrArg PowerSeries.C (one_sub_X_mul_polyDiffQuot _ _).symm
  have hEq_mul : PowerSeries.C (1 - z) * Q_div = PowerSeries.C (1 - z) * S_div :=
    hqp.trans hS_sum.tsum_eq
  have hEq : Q_div = S_div := by
    ext m
    have hm := congrArg (PowerSeries.coeff m) hEq_mul
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hm
    exact congrArg (fun p : Polynomial ℤ ↦ p.coeff _)
      (mul_left_cancel₀ one_sub_poly_X_ne_zero hm)
  set ev : Polynomial ℤ →+* ℤ := Polynomial.evalRingHom 1
  have hev := congrArg (PowerSeries.map ev) hEq
  have hev_RHS : PowerSeries.map ev S_div = fineSeries ℤ := by
    ext m; rw [PowerSeries.coeff_map]
    by_cases hm : m ∈ Set.range pentagonal
    · obtain ⟨k, rfl⟩ := hm
      have hScoeff : PowerSeries.coeff (pentagonal k) S_div = pq k := by
        dsimp only [S_div]; rw [PowerSeries.coeff_mk, pentagonal_injective.extend_apply]
      rw [hScoeff, coeff_fineSeries_pentagonal]
      dsimp only [ev, pq, z]
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_finsetSum,
        Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one, Int.cast_id]
      rw [Int.toNat_of_nonneg (three_sq_sub_four_add_one_nonneg k),
        Int.toNat_of_nonneg (three_sq_add_two_nonneg k)]; ring
    · have hScoeff : PowerSeries.coeff m S_div = 0 := by
        dsimp only [S_div]; rw [PowerSeries.coeff_mk, Function.extend_apply' _ _ _ hm]; rfl
      rw [hScoeff, coeff_fineSeries_eq_zero ℤ hm, map_zero]
  have hev_q : PowerSeries.map ev q = PowerSeries.X := by
    dsimp only [q, u, d, ev, z]; simp [Polynomial.eval_X]
  have hev_u : PowerSeries.map ev u = 1 := by
    dsimp only [u, ev, z]; simp [Polynomial.eval_X]
  have hev_d : PowerSeries.map ev d = PowerSeries.X := by simp [d]
  have hp_q : (∏' n : ℕ, (1 - q ^ (n + 1))) = ∏' n : ℕ, (1 - q * q ^ n) :=
    tprod_congr fun _ ↦ by rw [pow_succ']
  have hev_LHS : PowerSeries.map ev Q_div =
      PowerSeries.pentagonalSeries ℤ ^ 3 *
        (∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1))) ^ 2 := by
    dsimp only [Q_div]
    rw [hp_q, map_mul, map_mul, map_mul, map_mul,
      map_tprod_one_sub_mul_pow ev q hq, map_tprod_one_sub_mul_pow ev (u * q) hq,
      map_tprod_one_sub_mul_pow ev (u * d) hq, map_tprod_one_sub_mul_pow ev (u ^ 4 * d) hq2,
      map_tprod_one_sub_mul_pow ev d hq2]
    simp only [map_mul, map_pow, hev_q, hev_u, hev_d, one_pow, one_mul]
    have hP1 : (∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) * PowerSeries.X ^ n)) =
        PowerSeries.pentagonalSeries ℤ := by
      rw [← PowerSeries.WithPiTopology.tprod_one_sub_X_pow]
      exact tprod_congr fun _ ↦ by rw [pow_succ']
    have hodd : (∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) * (PowerSeries.X ^ 2) ^ n)) =
        ∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1)) :=
      tprod_congr fun _ ↦ by rw [← pow_mul, ← pow_succ']
    rw [hP1, hodd]; ring
  rw [hev_LHS, hev_RHS] at hev
  have hodd_mul := PowerSeries.tprod_one_sub_odd_mul_expand_two (R := ℤ)
  calc PowerSeries.pentagonalSeries ℤ ^ 5
      = PowerSeries.pentagonalSeries ℤ ^ 3 *
          ((∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1))) *
            PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ)) ^ 2 := by
          rw [hodd_mul]; ring
    _ = PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) ^ 2 *
          (PowerSeries.pentagonalSeries ℤ ^ 3 *
            (∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1))) ^ 2) := by ring
    _ = PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) ^ 2 * fineSeries ℤ :=
        by rw [hev]

/-- **Fine's Identity (`(-X; X)_∞` form, `main.tex` Section 4)**:
$(X; X)_\infty^3 = (-X; X)_\infty^2 \cdot \mathrm{fineSeries}(R)$ in `R⟦X⟧`. -/
theorem pentagonalSeries_cube_eq_tprod_sq_mul_fineSeries (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    PowerSeries.pentagonalSeries R ^ 3 =
      (∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (n + 1))) ^ 2 * fineSeries R := by
  have heul := PowerSeries.tprod_one_add_succ_mul_pentagonalSeries (R := R)
  have h5 := pentagonalSeries_pow_five_eq_mul_fineSeries R
  have hunit : IsUnit (PowerSeries.pentagonalSeries R ^ 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_pow, PowerSeries.constantCoeff_pentagonalSeries,
      one_pow]
    exact isUnit_one
  refine hunit.mul_left_cancel ?_
  calc PowerSeries.pentagonalSeries R ^ 2 * PowerSeries.pentagonalSeries R ^ 3
      = PowerSeries.pentagonalSeries R ^ 5 := by ring
    _ = PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) ^ 2 * fineSeries R := h5
    _ = ((∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (n + 1))) *
          PowerSeries.pentagonalSeries R) ^ 2 * fineSeries R := by rw [heul]
    _ = PowerSeries.pentagonalSeries R ^ 2 *
          ((∏' n : ℕ, (1 + (PowerSeries.X : R⟦X⟧) ^ (n + 1))) ^ 2 * fineSeries R) := by ring

/-- **Finite-support `finsum` coefficient extraction** for `f * fineSeries R`. -/
theorem coeff_mul_fineSeries {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (f * fineSeries R) =
      ∑ᶠ k : ℤ, ((1 - 6 * k : ℤ) : R) *
        Int.extendZero (fun m ↦ PowerSeries.coeff m f) ((n : ℤ) - pentagonal k) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hsum : Summable fun k : ℤ ↦ ((1 - 6 * k : ℤ) : R) • (PowerSeries.X : R⟦X⟧) ^ pentagonal k :=
    ((hasSum_fineSeries R).congr_fun fun k ↦ by
      simp [zsmul_eq_mul, Algebra.smul_def, PowerSeries.algebraMap_eq, map_ofNat]).summable
  have hB : ∀ k : ℤ, (n : ℤ) < |k| → n < pentagonal k := fun k hk ↦ by
    have hp := two_mul_natCast_pentagonal k
    have : 2 * (n : ℤ) < 2 * (pentagonal k : ℤ) := by
      rcases le_or_gt 0 k with h0 | h0
      · rw [abs_of_nonneg h0] at hk; nlinarith
      · rw [abs_of_neg h0] at hk; nlinarith
    omega
  rw [fineSeries_eq_tsum R, show (∑' k : ℤ, (1 - 6 * k : ℤ) • (PowerSeries.X : R⟦X⟧) ^
      pentagonal k) = ∑' k : ℤ, ((1 - 6 * k : ℤ) : R) • (PowerSeries.X : R⟦X⟧) ^ pentagonal k
    from tsum_congr fun k ↦ by
      simp [zsmul_eq_mul, Algebra.smul_def, PowerSeries.algebraMap_eq, map_ofNat]]
  exact PowerSeries.coeff_mul_tsum_int f hsum (B := n) hB

end FineIdentity

/-! ### Cooper's Identity and Sparse Quadratic Theta Series -/

section CooperIdentity

/-- Quadratic exponent $3n^2 + 2n \in \mathbb{N}$ of Cooper's theta series. -/
def cooperExp (n : ℤ) : ℕ := (3 * n ^ 2 + 2 * n).toNat

/-- Unfolding lemma for `cooperExp`. -/
lemma cooperExp_def (n : ℤ) : cooperExp n = (3 * n ^ 2 + 2 * n).toNat := rfl

@[simp, grind =] theorem natCast_cooperExp (n : ℤ) : (cooperExp n : ℤ) = 3 * n ^ 2 + 2 * n :=
  Int.toNat_of_nonneg (three_sq_add_two_nonneg n)

/-- `cooperExp : ℤ → ℕ` is injective. -/
theorem cooperExp_injective : Function.Injective cooperExp := by
  intro x y h
  have hz : (cooperExp x : ℤ) = (cooperExp y : ℤ) := congrArg Nat.cast h
  rw [natCast_cooperExp, natCast_cooperExp] at hz
  have hfac : (x - y) * (3 * (x + y) + 2) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hxy | h3
  · omega
  · omega

/-- **Cooper's sparse quadratic theta series**
$\sum_{n \in \mathbb{Z}} (-1)^n (3n + 1) X^{3n^2 + 2n}$ in `R⟦X⟧`. -/
noncomputable def cooperSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk (Function.extend cooperExp
    (fun n : ℤ ↦ (((n.negOnePow : ℤ) * (3 * n + 1) : ℤ) : R)) 0)

/-- Unfolding lemma for `cooperSeries`. -/
lemma cooperSeries_def (R : Type*) [CommRing R] :
    cooperSeries R = PowerSeries.mk (Function.extend cooperExp
      (fun n : ℤ ↦ (((n.negOnePow : ℤ) * (3 * n + 1) : ℤ) : R)) 0) := rfl

@[simp, grind =] theorem coeff_cooperSeries_cooperExp (R : Type*) [CommRing R] (n : ℤ) :
    PowerSeries.coeff (cooperExp n) (cooperSeries R) =
      (((n.negOnePow : ℤ) * (3 * n + 1) : ℤ) : R) := by
  rw [cooperSeries, PowerSeries.coeff_mk, cooperExp_injective.extend_apply]

theorem coeff_cooperSeries_eq_zero (R : Type*) [CommRing R] {m : ℕ}
    (hm : m ∉ Set.range cooperExp) :
    PowerSeries.coeff m (cooperSeries R) = 0 := by
  rw [cooperSeries, PowerSeries.coeff_mk, Function.extend_apply' _ _ _ hm]; rfl

@[simp, grind =] theorem constantCoeff_cooperSeries (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (cooperSeries R) = 1 := by
  have h0 : cooperExp 0 = 0 := rfl
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← h0, coeff_cooperSeries_cooperExp]
  simp

/-- `cooperSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_cooperSeries (R : Type*) [CommRing R] : IsUnit (cooperSeries R) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

@[simp] theorem map_cooperSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (cooperSeries R) = cooperSeries S := by
  ext m; rw [PowerSeries.coeff_map]
  by_cases hm : m ∈ Set.range cooperExp
  · obtain ⟨n, rfl⟩ := hm; simp [map_mul, map_add, map_ofNat]
  · rw [coeff_cooperSeries_eq_zero R hm, coeff_cooperSeries_eq_zero S hm, map_zero]

/-- Bilateral `HasSum` expansion of `cooperSeries R` in `PowerSeries.WithPiTopology`. -/
theorem hasSum_cooperSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun n : ℤ ↦ ((n.negOnePow : ℤ) * (3 * n + 1) : ℤ) •
        (PowerSeries.X : R⟦X⟧) ^ cooperExp n) (cooperSeries R) := by
  refine ((cooperExp_injective.hasSum_iff fun m hm ↦ ?_).mpr
    (cooperSeries R).hasSum_of_monomials_self).congr_fun fun n ↦ ?_
  · simp [PowerSeries.monomial_eq_C_mul_X_pow, coeff_cooperSeries_eq_zero R hm]
  · dsimp only [Function.comp_apply]
    rw [PowerSeries.monomial_eq_C_mul_X_pow, coeff_cooperSeries_cooperExp, zsmul_eq_mul,
      PowerSeries.C_eq_algebraMap]; simp [PowerSeries.algebraMap_eq, map_ofNat]

/-- `tsum` representation of `cooperSeries R` in `PowerSeries.WithPiTopology`. -/
theorem cooperSeries_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    cooperSeries R = ∑' n : ℤ, ((n.negOnePow : ℤ) * (3 * n + 1) : ℤ) •
      (PowerSeries.X : R⟦X⟧) ^ cooperExp n :=
  (hasSum_cooperSeries R).tsum_eq.symm

/-- **Cooper's Identity** (`main.tex` Section 7.4, Cooper Eq. (0.47) with $q \mapsto -q$):
$(X^2; X^2)_\infty^5 = (X; X)_\infty^2 \cdot \mathrm{cooperSeries}(R)$ in `R⟦X⟧`. -/
theorem expand_two_pentagonalSeries_pow_five_eq_mul_cooperSeries (R : Type*) [CommRing R] :
    PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) ^ 5 =
      PowerSeries.pentagonalSeries R ^ 2 * cooperSeries R := by
  suffices hZ : PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) ^ 5 =
      PowerSeries.pentagonalSeries ℤ ^ 2 * cooperSeries ℤ by
    have hm := congrArg (PowerSeries.map (Int.castRingHom R)) hZ
    simpa only [map_pow, map_mul, PowerSeries.map_pentagonalSeries, PowerSeries.map_expand,
      map_cooperSeries] using hm
  let : TopologicalSpace (Polynomial ℤ) := ⊥
  have : DiscreteTopology (Polynomial ℤ) := ⟨rfl⟩
  let : TopologicalSpace ℤ := ⊥; have : DiscreteTopology ℤ := ⟨rfl⟩
  set z : Polynomial ℤ := Polynomial.X
  set u : (Polynomial ℤ)⟦X⟧ := -PowerSeries.X
  set d : (Polynomial ℤ)⟦X⟧ := PowerSeries.C z
  have hu : PowerSeries.constantCoeff u = 0 := by simp [u]
  have hqp := tprod_quintuple_product (u := u) (d := d) (Or.inl hu)
  dsimp only at hqp
  set q : (Polynomial ℤ)⟦X⟧ := u ^ 2 * d
  have hq : PowerSeries.constantCoeff q = 0 := by simp [q, u]
  have hq2 : PowerSeries.constantCoeff (q ^ 2) = 0 := by simp [hq]
  rw [tprod_one_sub_mul_pow_shift d hq2, show 1 - d = PowerSeries.C (1 - z) by simp [d]] at hqp
  set Q_div : (Polynomial ℤ)⟦X⟧ :=
    (∏' n : ℕ, (1 - q ^ (n + 1))) * (∏' n : ℕ, (1 - u * q ^ n)) *
      (∏' n : ℕ, (1 - (u * d) * q ^ n)) * (∏' n : ℕ, (1 - (u ^ 4 * d) * (q ^ 2) ^ n)) *
      (∏' n : ℕ, (1 - (d * q ^ 2) * (q ^ 2) ^ n))
  have hLHS_rew : (∏' n : ℕ, (1 - q ^ (n + 1))) * (∏' n : ℕ, (1 - u * q ^ n)) *
      (∏' n : ℕ, (1 - (u * d) * q ^ n)) * (∏' n : ℕ, (1 - (u ^ 4 * d) * (q ^ 2) ^ n)) *
      (PowerSeries.C (1 - z) * ∏' n : ℕ, (1 - (d * q ^ 2) * (q ^ 2) ^ n)) =
      PowerSeries.C (1 - z) * Q_div := by dsimp only [Q_div]; ring
  rw [hLHS_rew] at hqp
  have hb1 := summable_quintuple_branch_left (u := u) (d := d) (Or.inl hu)
  have hb2 := summable_quintuple_branch_right (u := u) (d := d) (Or.inl hu)
  have hRHS_rew : (∑' k : ℤ, (u ^ (3 * k ^ 2 + 2 * k).toNat -
        u ^ (3 * k ^ 2 - 4 * k + 1).toNat) * d ^ pentagonal k) =
      ∑' k : ℤ, u ^ cooperExp k * (d ^ pentagonal k - d ^ pentagonal (k + 1)) := by
    have hsplit : (∑' k : ℤ, (u ^ (3 * k ^ 2 + 2 * k).toNat -
          u ^ (3 * k ^ 2 - 4 * k + 1).toNat) * d ^ pentagonal k) =
        (∑' k : ℤ, u ^ (3 * k ^ 2 + 2 * k).toNat * d ^ pentagonal k) -
          ∑' k : ℤ, u ^ (3 * k ^ 2 - 4 * k + 1).toNat * d ^ pentagonal k := by
      rw [← hb1.tsum_sub hb2]; exact tsum_congr fun k ↦ sub_mul _ _ _
    have hshift : (∑' k : ℤ, u ^ (3 * k ^ 2 - 4 * k + 1).toNat * d ^ pentagonal k) =
        ∑' k : ℤ, u ^ cooperExp k * d ^ pentagonal (k + 1) := by
      rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
      refine tsum_congr fun k ↦ ?_; dsimp only [cooperExp]
      congr 2; congr 1; simp only [Equiv.coe_addRight]; ring
    have hb2' : Summable fun k : ℤ ↦ u ^ cooperExp k * d ^ pentagonal (k + 1) := by
      refine ((Equiv.addRight (1 : ℤ)).summable_iff.mpr hb2).congr fun k ↦ ?_
      dsimp only [Function.comp_apply, cooperExp]; congr 2; congr 1
      simp only [Equiv.coe_addRight]; ring
    rw [hsplit, hshift, ← hb1.tsum_sub hb2']
    exact tsum_congr fun k ↦ by rw [cooperExp, mul_sub]
  rw [hRHS_rew] at hqp
  let cq : ℤ → Polynomial ℤ := fun k ↦
    (k.negOnePow : ℤ) •
      (∑ j ∈ Finset.range (pentagonal (k + 1)), z ^ j - ∑ j ∈ Finset.range (pentagonal k), z ^ j)
  set S_div : (Polynomial ℤ)⟦X⟧ := PowerSeries.mk (Function.extend cooperExp cq 0)
  have hS_sum : HasSum (fun k : ℤ ↦ u ^ cooperExp k * (d ^ pentagonal k - d ^ pentagonal (k + 1)))
      (PowerSeries.C (1 - z) * S_div) := by
    refine ((cooperExp_injective.hasSum_iff fun m hm ↦ ?_).mpr
      (PowerSeries.C (1 - z) * S_div).hasSum_of_monomials_self).congr_fun fun k ↦ ?_
    · rw [PowerSeries.monomial_eq_C_mul_X_pow, PowerSeries.coeff_C_mul]
      change PowerSeries.C ((1 - z) * PowerSeries.coeff m S_div) * PowerSeries.X ^ m = 0
      rw [show PowerSeries.coeff m S_div = 0 from by
        dsimp only [S_div]; rw [PowerSeries.coeff_mk, Function.extend_apply' _ _ _ hm]; rfl]
      simp
    · dsimp only [Function.comp_apply, u, d]
      rw [PowerSeries.monomial_eq_C_mul_X_pow, PowerSeries.coeff_C_mul]
      have hScoeff : PowerSeries.coeff (cooperExp k) S_div = cq k := by
        dsimp only [S_div]; rw [PowerSeries.coeff_mk, cooperExp_injective.extend_apply]
      have hu_pow : (-PowerSeries.X : (Polynomial ℤ)⟦X⟧) ^ cooperExp k =
          PowerSeries.C ((k.negOnePow : ℤ) : Polynomial ℤ) * PowerSeries.X ^ cooperExp k := by
        rw [neg_pow, show (-1 : (Polynomial ℤ)⟦X⟧) ^ cooperExp k =
          PowerSeries.C (((-1 : ℤ) ^ cooperExp k : ℤ) : Polynomial ℤ) by simp,
          cooperExp, negOnePow_three_sq_add_two]
      rw [hScoeff, hu_pow, ← map_pow, ← map_pow, ← map_sub,
        mul_comm (_ * PowerSeries.X ^ cooperExp k), ← mul_assoc, ← map_mul]
      congr 2; dsimp only [cq, z]
      rw [zsmul_eq_mul, mul_left_comm (1 - Polynomial.X), one_sub_X_mul_polyDiffQuot, mul_comm]
  have hEq_mul : PowerSeries.C (1 - z) * Q_div = PowerSeries.C (1 - z) * S_div :=
    hqp.trans hS_sum.tsum_eq
  have hEq : Q_div = S_div := by
    ext m
    have hm := congrArg (PowerSeries.coeff m) hEq_mul
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hm
    exact congrArg (fun p : Polynomial ℤ ↦ p.coeff _)
      (mul_left_cancel₀ one_sub_poly_X_ne_zero hm)
  set ev : Polynomial ℤ →+* ℤ := Polynomial.evalRingHom 1
  have hev := congrArg (PowerSeries.map ev) hEq
  have hev_RHS : PowerSeries.map ev S_div = cooperSeries ℤ := by
    ext m; rw [PowerSeries.coeff_map]
    by_cases hm : m ∈ Set.range cooperExp
    · obtain ⟨k, rfl⟩ := hm
      have hScoeff : PowerSeries.coeff (cooperExp k) S_div = cq k := by
        dsimp only [S_div]; rw [PowerSeries.coeff_mk, cooperExp_injective.extend_apply]
      rw [hScoeff, coeff_cooperSeries_cooperExp]
      dsimp only [ev, cq, z]
      rw [zsmul_eq_mul, map_mul, map_intCast, Polynomial.coe_evalRingHom, Polynomial.eval_sub,
        Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one, Int.cast_id]
      have hp1 := two_mul_natCast_pentagonal k
      have hp2 := two_mul_natCast_pentagonal (k + 1)
      congr 1; linarith
    · have hScoeff : PowerSeries.coeff m S_div = 0 := by
        dsimp only [S_div]; rw [PowerSeries.coeff_mk, Function.extend_apply' _ _ _ hm]; rfl
      rw [hScoeff, coeff_cooperSeries_eq_zero ℤ hm, map_zero]
  have hev_q : PowerSeries.map ev q = PowerSeries.X ^ 2 := by
    dsimp only [q, u, d, ev, z]; simp [Polynomial.eval_X]
  have hev_u : PowerSeries.map ev u = -PowerSeries.X := by simp [u]
  have hev_d : PowerSeries.map ev d = 1 := by dsimp only [d, ev, z]; simp [Polynomial.eval_X]
  have hp_q : (∏' n : ℕ, (1 - q ^ (n + 1))) = ∏' n : ℕ, (1 - q * q ^ n) :=
    tprod_congr fun _ ↦ by rw [pow_succ']
  have hev_LHS : PowerSeries.map ev Q_div =
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) *
        (∏' n : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1))) ^ 2 *
        PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries ℤ) ^ 2 := by
    dsimp only [Q_div]
    rw [hp_q, map_mul, map_mul, map_mul, map_mul,
      map_tprod_one_sub_mul_pow ev q hq, map_tprod_one_sub_mul_pow ev u hq,
      map_tprod_one_sub_mul_pow ev (u * d) hq, map_tprod_one_sub_mul_pow ev (u ^ 4 * d) hq2,
      map_tprod_one_sub_mul_pow ev (d * q ^ 2) hq2]
    simp only [map_mul, map_pow, hev_q, hev_u, hev_d, mul_one, one_mul,
      show (-PowerSeries.X : ℤ⟦X⟧) ^ 4 = PowerSeries.X ^ 4 by ring,
      show ((PowerSeries.X : ℤ⟦X⟧) ^ 2) ^ 2 = PowerSeries.X ^ 4 by ring]
    have hE2 : (∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2 * (PowerSeries.X ^ 2) ^ n)) =
        PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) := by
      rw [PowerSeries.expand_pentagonalSeries_eq_tprod]
      exact tprod_congr fun _ ↦ by rw [← pow_mul, ← pow_add, mul_add_one, add_comm]
    have hE4 : (∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 4 * (PowerSeries.X ^ 4) ^ n)) =
        PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries ℤ) := by
      rw [PowerSeries.expand_pentagonalSeries_eq_tprod]
      exact tprod_congr fun _ ↦ by rw [← pow_mul, ← pow_add, mul_add_one, add_comm]
    have hodd : (∏' n : ℕ, (1 - -(PowerSeries.X : ℤ⟦X⟧) * (PowerSeries.X ^ 2) ^ n)) =
        ∏' n : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1)) :=
      tprod_congr fun _ ↦ by rw [← pow_mul, neg_mul, ← pow_succ', sub_neg_eq_add]
    rw [hE2, hE4, hodd]; ring
  rw [hev_LHS, hev_RHS] at hev
  have hP1 := (PowerSeries.tprod_one_sub_odd_mul_expand_two (R := ℤ)).symm
  have hpm : (∏' n : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1))) *
      (∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1))) *
      PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries ℤ) =
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) := by
    rw [PowerSeries.tprod_one_add_odd_mul_tprod_one_sub_odd,
      PowerSeries.tprod_one_sub_four_add_two_mul_expand_four]
  calc PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) ^ 5
      = PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) ^ 3 *
          ((∏' n : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1))) *
            (∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1))) *
            PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries ℤ)) ^ 2 := by
          rw [hpm]; ring
    _ = ((∏' n : ℕ, (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1))) *
          PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ)) ^ 2 *
        (PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℤ) *
          (∏' n : ℕ, (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n + 1))) ^ 2 *
          PowerSeries.expand 4 (NeZero.ne 4) (PowerSeries.pentagonalSeries ℤ) ^ 2) := by ring
    _ = PowerSeries.pentagonalSeries ℤ ^ 2 * cooperSeries ℤ := by rw [← hP1, hev]

/-- **Finite-support `finsum` coefficient extraction** for `f * cooperSeries R`. -/
theorem coeff_mul_cooperSeries {R : Type*} [CommRing R] (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (f * cooperSeries R) =
      ∑ᶠ k : ℤ, (((k.negOnePow : ℤ) * (3 * k + 1) : ℤ) : R) *
        Int.extendZero (fun m ↦ PowerSeries.coeff m f) ((n : ℤ) - cooperExp k) := by
  let : TopologicalSpace R := ⊥; have : DiscreteTopology R := ⟨rfl⟩
  have hsum : Summable fun k : ℤ ↦ (((k.negOnePow : ℤ) * (3 * k + 1) : ℤ) : R) •
      (PowerSeries.X : R⟦X⟧) ^ cooperExp k :=
    ((hasSum_cooperSeries R).congr_fun fun k ↦ by
      simp [zsmul_eq_mul, Algebra.smul_def, PowerSeries.algebraMap_eq, map_ofNat]).summable
  have hB : ∀ k : ℤ, (n : ℤ) < |k| → n < cooperExp k := fun k hk ↦ by
    have : (n : ℤ) < cooperExp k := by
      rw [natCast_cooperExp]
      rcases le_or_gt 0 k with h0 | h0
      · rw [abs_of_nonneg h0] at hk; nlinarith
      · rw [abs_of_neg h0] at hk; nlinarith
    omega
  rw [cooperSeries_eq_tsum R, show (∑' k : ℤ, ((k.negOnePow : ℤ) * (3 * k + 1) : ℤ) •
      (PowerSeries.X : R⟦X⟧) ^ cooperExp k) = ∑' k : ℤ,
      (((k.negOnePow : ℤ) * (3 * k + 1) : ℤ) : R) • (PowerSeries.X : R⟦X⟧) ^ cooperExp k from
    tsum_congr fun k ↦ by
      simp [zsmul_eq_mul, Algebra.smul_def, PowerSeries.algebraMap_eq, map_ofNat]]
  exact PowerSeries.coeff_mul_tsum_int f hsum (B := n) hB

end CooperIdentity

end Papers.arxiv_2505_19991
