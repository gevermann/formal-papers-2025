module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishnu Paudel, James A. Sellers, Haiyang
   Wang, "Elementary Proofs of Recent Congruences for Overpartitions Wherein Non-Overlined Parts
   are Not Divisible by 6", arXiv:2508.03927, https://arxiv.org/abs/2508.03927. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2508_03927.FSeriesBase

/-!
# Section 1 Two-Dissection Identities for $f_1 / f_3^3$ and $f_1^3 / f_3$

This module formalizes the two 2-dissection identities from Section 1 of
`Overpartitions6-regular.tex` (`arXiv:2508.03927`) over any
commutative ring `R`:

* `Papers.arxiv_2508_03927.fSeries_one_mul_invFSeries_three_cube`:
  $f_1 f_3^{-3} = f_2 f_4^2 f_{12}^2 f_6^{-7} - X f_2^3 f_{12}^6 f_4^{-2} f_6^{-9}$.
* `Papers.arxiv_2508_03927.fSeries_one_cube_mul_invFSeries_three`:
  $f_1^3 f_3^{-1} = f_4^3 f_{12}^{-1} - 3 X f_2^2 f_{12}^3 f_4^{-1} f_6^{-2}$.

## Method of proof

Using Jacobi's cube identity (`fSeries_one_cube_eq_jacobiCubeSeries`) and Ramanujan's theta
series (`PowerSeries.ramanujanPhi`, `PowerSeries.ramanujanPsi`), we establish the bilateral
sum identities
$$f_1^3 \psi(X^3) = f_4^3 \varphi(-X^6) - 3 X \varphi(-X^2) f_{12}^3, \qquad
  \psi(X) f_3^3 = f_4^3 \varphi(-X^6) + X \varphi(-X^2) f_{12}^3$$
over `ℤ` via the quadratic form identity $(x + 3y)^2 + 3(x - y)^2 = 4(x^2 + 3y^2)$ and the
exact bijection between odd pairs $(2a + 1, 2b + 1)$ and opposite-parity pairs $(x, y)$ under
$(x, y) \mapsto (x + 3y, \pm(x - y))$. Substituting $\psi(X) = f_2^2 f_1^{-1}$ and
$\varphi(-X) = f_1^2 f_2^{-1}$, rescaling $X \mapsto -X$ via `rescale_neg_one_fSeries`, and
transferring along `PowerSeries.map (Int.castRingHom R)` yields both 2-dissections over any
commutative ring `R`.

## Source correspondence

Corresponds to Section 1 (lines 198–206) of
`Overpartitions6-regular.tex` (`arXiv:2508.03927`):

* `\eqref{f1/f33}` (line 200): `fSeries_one_mul_invFSeries_three_cube`.
* `\eqref{f13/f3}` (line 201): `fSeries_one_cube_mul_invFSeries_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_03927

open PowerSeries

/-! ### Bilateral Series Windows and Convolution over `ℤ` -/

private def triInt (a : ℤ) : ℕ := (a * (a + 1) / 2).toNat

private lemma two_mul_tri_nat (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))

private lemma two_mul_triInt (a : ℤ) : 2 * (triInt a : ℤ) = a * (a + 1) := by
  have heven : Even (a * (a + 1)) := by
    rcases Int.even_or_odd a with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r * (2 * r + 1), by ring⟩
    · exact ⟨(2 * r + 1) * (r + 1), by ring⟩
  have hnonneg : 0 ≤ a * (a + 1) := by
    rcases Int.lt_trichotomy a 0 with ha | rfl | ha
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · norm_num
    · exact mul_nonneg (by omega) (by omega)
  have hdiv : 2 * (a * (a + 1) / 2) = a * (a + 1) :=
    Int.mul_ediv_cancel' (even_iff_two_dvd.mp heven)
  have htoNat : ((a * (a + 1) / 2).toNat : ℤ) = a * (a + 1) / 2 :=
    Int.toNat_of_nonneg (Int.ediv_nonneg hnonneg (by norm_num))
  simp only [triInt, htoNat, hdiv]

private lemma triInt_ofNat (k : ℕ) : triInt (k : ℤ) = k * (k + 1) / 2 := by
  have h1 := two_mul_triInt (k : ℤ)
  have h2 := two_mul_tri_nat k
  zify at h2 ⊢
  linarith

private lemma triInt_negSucc (k : ℕ) : triInt (Int.negSucc k) = k * (k + 1) / 2 := by
  have h1 := two_mul_triInt (Int.negSucc k)
  have h2 := two_mul_tri_nat k
  rw [Int.negSucc_eq] at h1 ⊢
  zify at h2 ⊢
  linarith

private lemma triInt_mem_Icc {a B : ℤ} {n : ℕ} (h : triInt a ≤ n) (hB : (n : ℤ) + 1 ≤ B) :
    a ∈ Finset.Icc (-B) B := by
  rw [Finset.mem_Icc]
  cases a with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, triInt_ofNat] at h ⊢
    have hk : k ≤ n := by
      rcases k with _ | m
      · exact Nat.zero_le n
      · have h2 := two_mul_tri_nat (m + 1)
        nlinarith
    have hk' : (k : ℤ) ≤ n := Int.ofNat_le.mpr hk
    constructor <;> omega
  | negSucc k =>
    rw [triInt_negSucc] at h
    have hk : k ≤ n := by
      rcases k with _ | m
      · exact Nat.zero_le n
      · have h2 := two_mul_tri_nat (m + 1)
        nlinarith
    rw [Int.negSucc_eq]
    have hk' : (k : ℤ) ≤ n := Int.ofNat_le.mpr hk
    constructor <;> omega

private lemma sq_mem_Icc {a B : ℤ} {d n : ℕ} (hd : 1 ≤ d) (h : d * a.natAbs ^ 2 ≤ n)
    (hB : (n : ℤ) + 1 ≤ B) : a ∈ Finset.Icc (-B) B := by
  rw [Finset.mem_Icc]
  have ha : (a.natAbs : ℤ) ≤ n := by
    have : a.natAbs ≤ n := by nlinarith
    exact Int.ofNat_le.mpr this
  rcases Int.natAbs_eq a with h1 | h1 <;> constructor <;> omega

private lemma sum_Icc_int_split (B : ℤ) (hB : 1 ≤ B) (f : ℤ → ℤ) :
    (∑ a ∈ Finset.Icc (-B) B, f a) =
      (∑ k ∈ Finset.range (B.toNat + 1), f (k : ℤ)) +
        ∑ k ∈ Finset.range B.toNat, f (Int.negSucc k) := by
  have hB_eq : (B.toNat : ℤ) = B := Int.toNat_of_nonneg (by omega)
  have hdisj : Disjoint (Finset.Icc (0 : ℤ) B) (Finset.Icc (-B) (-1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : Finset.Icc (-B) B = Finset.Icc (0 : ℤ) B ∪ Finset.Icc (-B) (-1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  · refine (Finset.sum_nbij' (fun k : ℕ ↦ (k : ℤ)) Int.toNat
      (fun k hk ↦ by
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc]
        omega)
      (fun x hx ↦ by
        rw [Finset.mem_Icc] at hx
        rw [Finset.mem_range]
        omega)
      (fun k _ ↦ Int.toNat_natCast k)
      (fun x hx ↦ Int.toNat_of_nonneg (Finset.mem_Icc.mp hx).1)
      (fun _ _ ↦ rfl)).symm
  · refine (Finset.sum_nbij' Int.negSucc (fun x : ℤ ↦ (-x - 1).toNat)
      (fun k hk ↦ by
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc, Int.negSucc_eq]
        omega)
      (fun x hx ↦ by
        rw [Finset.mem_Icc] at hx
        rw [Finset.mem_range]
        omega)
      (fun k _ ↦ by
        rw [Int.negSucc_eq]
        have : -(-(k + 1 : ℤ)) - 1 = (k : ℤ) := by ring
        rw [this, Int.toNat_natCast])
      (fun x hx ↦ by
        rw [Finset.mem_Icc] at hx
        rw [Int.negSucc_eq]
        have : (-x - 1).toNat = -x - 1 := Int.toNat_of_nonneg (by omega)
        omega)
      (fun _ _ ↦ rfl)).symm

private lemma coeff_expand_ramanujanPhi_int {d : ℕ} (hd : d ≠ 0) (n : ℕ) {B : ℤ}
    (hB : (n : ℤ) + 1 ≤ B) :
    coeff n (PowerSeries.expand d hd (PowerSeries.ramanujanPhi ℤ)) =
      ∑ m ∈ Finset.Icc (-B) B, if d * m.natAbs ^ 2 = n then (1 : ℤ) else 0 := by
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
  have hB1 : 1 ≤ B := by omega
  rw [sum_Icc_int_split B hB1]
  by_cases hdvd : d ∣ n
  · obtain ⟨q, rfl⟩ := hdvd
    rw [coeff_expand_mul]
    simp only [Int.natAbs_natCast, Int.natAbs_negSucc,
      Nat.mul_left_cancel_iff (Nat.pos_of_ne_zero hd)]
    by_cases hq0 : q = 0
    · subst hq0
      rw [coeff_ramanujanPhi_zero]
      have h1 : (∑ k ∈ Finset.range (B.toNat + 1), if k ^ 2 = 0 then (1 : ℤ) else 0) = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro k _ hk; simp [hk]
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0
      have h2 : (∑ k ∈ Finset.range B.toNat, if (k + 1) ^ 2 = 0 then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp
      rw [h1, h2, add_zero]
    · by_cases hsq : Nat.sqrt q ^ 2 = q
      · rw [coeff_ramanujanPhi]
        simp only [hq0, hsq, ↓reduceIte]
        set r := Nat.sqrt q
        have hr0 : 1 ≤ r := Nat.pos_of_ne_zero fun h ↦ hq0 (by rw [← hsq, h]; norm_num)
        have hr_le : r ≤ B.toNat := by
          have : r ≤ d * q := by nlinarith
          omega
        have h1 : (∑ k ∈ Finset.range (B.toNat + 1), if k ^ 2 = q then (1 : ℤ) else 0) = 1 := by
          rw [Finset.sum_eq_single r]
          · simp [hsq]
          · intro k _ hk
            simp only [ite_eq_right_iff, one_ne_zero, imp_false]
            intro hkq
            exact hk (Nat.pow_left_injective two_ne_zero (hkq.trans hsq.symm))
          · intro hr; exact absurd (Finset.mem_range.mpr (by omega)) hr
        have h2 : (∑ k ∈ Finset.range B.toNat, if (k + 1) ^ 2 = q then (1 : ℤ) else 0) = 1 := by
          rw [Finset.sum_eq_single (r - 1)]
          · have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr0
            simp [hr1, hsq]
          · intro k _ hk
            simp only [ite_eq_right_iff, one_ne_zero, imp_false]
            intro hkq
            have := Nat.pow_left_injective two_ne_zero (hkq.trans hsq.symm)
            omega
          · intro hr; exact absurd (Finset.mem_range.mpr (by omega)) hr
        rw [h1, h2]
        norm_num
      · rw [coeff_ramanujanPhi]
        simp only [hq0, hsq, ↓reduceIte]
        have h1 : (∑ k ∈ Finset.range (B.toNat + 1), if k ^ 2 = q then (1 : ℤ) else 0) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hkq ↦
            absurd (by rw [← hkq, show k ^ 2 = k * k from sq k, Nat.sqrt_eq, sq]) hsq
        have h2 : (∑ k ∈ Finset.range B.toNat, if (k + 1) ^ 2 = q then (1 : ℤ) else 0) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hkq ↦
            absurd (by
              rw [← hkq, show (k + 1) ^ 2 = (k + 1) * (k + 1) from sq _, Nat.sqrt_eq, sq]) hsq
        rw [h1, h2, add_zero]
  · rw [coeff_expand_of_not_dvd d hd _ hdvd]
    have h1 : (∑ k ∈ Finset.range (B.toNat + 1),
        if d * (k : ℤ).natAbs ^ 2 = n then (1 : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨_, h.symm⟩ hdvd
    have h2 : (∑ k ∈ Finset.range B.toNat,
        if d * (Int.negSucc k).natAbs ^ 2 = n then (1 : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨_, h.symm⟩ hdvd
    rw [h1, h2, add_zero]

private lemma coe_negOnePow_int (m : ℤ) : (m.negOnePow : ℤ) = (-1 : ℤ) ^ m.natAbs := by
  have hnat : ∀ k : ℕ, ((k : ℤ).negOnePow : ℤ) = (-1 : ℤ) ^ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, Int.negOnePow_add, Int.negOnePow_one,
        Units.val_mul, Units.val_neg, Units.val_one, ih, pow_succ]
  cases m with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, Int.natAbs_natCast] using hnat k
  | negSucc k =>
    have hk : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := Nat.cast_succ k
    rw [Int.negSucc_eq, Int.negOnePow_neg, Int.natAbs_neg,
      ← hk, Int.natAbs_natCast, hnat (k + 1), pow_succ]

private lemma coeff_expand_rescale_ramanujanPhi_int {d : ℕ} (hd : d ≠ 0) (n : ℕ) {B : ℤ}
    (hB : (n : ℤ) + 1 ≤ B) :
    coeff n (PowerSeries.expand d hd (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ))) =
      ∑ m ∈ Finset.Icc (-B) B, if d * m.natAbs ^ 2 = n then (m.negOnePow : ℤ) else 0 := by
  by_cases hdvd : d ∣ n
  · obtain ⟨q, rfl⟩ := hdvd
    have hphi := coeff_expand_ramanujanPhi_int hd (d * q) hB
    rw [coeff_expand_mul] at hphi
    rw [coeff_expand_mul, coeff_rescale, hphi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs with h
    · have hq : m.natAbs ^ 2 = q := Nat.mul_left_cancel (Nat.pos_of_ne_zero hd) h
      rw [mul_one, ← hq, coe_negOnePow_int]
      rcases Nat.even_or_odd m.natAbs with ⟨r, hr⟩ | ⟨r, hr⟩
      · rw [hr, (show Even ((r + r) ^ 2) from ⟨2 * r ^ 2, by ring⟩).neg_one_pow,
          (show Even (r + r) from ⟨r, rfl⟩).neg_one_pow]
      · rw [hr, (show Odd ((2 * r + 1) ^ 2) from ⟨2 * r ^ 2 + 2 * r, by ring⟩).neg_one_pow,
          (show Odd (2 * r + 1) from ⟨r, rfl⟩).neg_one_pow]
    · simp
  · rw [coeff_expand_of_not_dvd d hd _ hdvd]
    refine (Finset.sum_eq_zero fun m _ ↦ ?_).symm
    exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨_, h.symm⟩ hdvd

private lemma two_mul_coeff_expand_ramanujanPsi_int {d : ℕ} (hd : d ≠ 0) (n : ℕ) {B : ℤ}
    (hB : (n : ℤ) + 1 ≤ B) :
    2 * coeff n (PowerSeries.expand d hd (PowerSeries.ramanujanPsi ℤ)) =
      ∑ a ∈ Finset.Icc (-B) B, if d * triInt a = n then (1 : ℤ) else 0 := by
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
  have hB1 : 1 ≤ B := by omega
  rw [sum_Icc_int_split B hB1]
  suffices hpart : ∀ M : ℕ, (n : ℤ) ≤ M →
      (∑ k ∈ Finset.range (M + 1), if d * (k * (k + 1) / 2) = n then (1 : ℤ) else 0) =
        coeff n (PowerSeries.expand d hd (PowerSeries.ramanujanPsi ℤ)) by
    have h1 := hpart B.toNat (by omega)
    have h2 := hpart (B.toNat - 1) (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ B.toNat by omega)] at h2
    simp only [triInt_ofNat, triInt_negSucc]
    rw [h1, h2, two_mul]
  intro M hM
  by_cases hdvd : d ∣ n
  · obtain ⟨q, rfl⟩ := hdvd
    rw [coeff_expand_mul, coeff_ramanujanPsi]
    dsimp only
    set k0 := (Nat.sqrt (8 * q + 1) - 1) / 2
    by_cases htri : k0 * (k0 + 1) / 2 = q
    · simp only [htri, ↓reduceIte]
      have hk0_le : k0 ≤ M := by
        have hk0q : k0 ≤ q := by
          rcases k0 with _ | m
          · exact Nat.zero_le q
          · have := two_mul_tri_nat (m + 1); nlinarith
        have hqd : q ≤ d * q := Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero hd)
        omega
      rw [Finset.sum_eq_single k0]
      · simp [htri]
      · intro k _ hk
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        intro hkd
        have hkq : k * (k + 1) / 2 = q :=
          Nat.mul_left_cancel (Nat.pos_of_ne_zero hd) hkd
        have hsqrt : (Nat.sqrt (8 * (k * (k + 1) / 2) + 1) - 1) / 2 = k := by
          have he : 8 * (k * (k + 1) / 2) + 1 = (2 * k + 1) * (2 * k + 1) := by
            have := two_mul_tri_nat k; linarith
          rw [he, Nat.sqrt_eq]; omega
        rw [hkq] at hsqrt
        exact hk hsqrt.symm
      · intro hk0; exact absurd (Finset.mem_range.mpr (by omega)) hk0
    · simp only [htri, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hkd ↦ absurd ?_ htri
      have hkq : k * (k + 1) / 2 = q := Nat.mul_left_cancel (Nat.pos_of_ne_zero hd) hkd
      have hsqrt : (Nat.sqrt (8 * (k * (k + 1) / 2) + 1) - 1) / 2 = k := by
        have he : 8 * (k * (k + 1) / 2) + 1 = (2 * k + 1) * (2 * k + 1) := by
          have := two_mul_tri_nat k; linarith
        rw [he, Nat.sqrt_eq]; omega
      rw [hkq] at hsqrt
      change k0 = k at hsqrt
      rw [hsqrt, hkq]
  · rw [coeff_expand_of_not_dvd d hd _ hdvd]
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨_, h.symm⟩ hdvd

private lemma two_mul_coeff_fSeries_cube_int (d : ℕ) [NeZero d] (n : ℕ) {B : ℤ}
    (hB : (n : ℤ) + 1 ≤ B) :
    2 * coeff n (fSeries d ℤ ^ 3) =
      ∑ a ∈ Finset.Icc (-B) B, if d * triInt a = n then a.negOnePow * (2 * a + 1) else 0 := by
  have hd : d ≠ 0 := NeZero.ne d
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd
  have hB1 : 1 ≤ B := by omega
  have hcube : fSeries d ℤ ^ 3 = PowerSeries.expand d hd (PowerSeries.jacobiCubeSeries ℤ) := by
    rw [fSeries_def, ← map_pow, ← fSeries_one ℤ, fSeries_one_cube_eq_jacobiCubeSeries]
  rw [hcube, sum_Icc_int_split B hB1]
  suffices hpart : ∀ M : ℕ, (n : ℤ) ≤ M →
      (∑ k ∈ Finset.range (M + 1),
        if d * (k * (k + 1) / 2) = n then (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) else 0) =
        coeff n (PowerSeries.expand d hd (PowerSeries.jacobiCubeSeries ℤ)) by
    have h1 := hpart B.toNat (by omega)
    have h2 := hpart (B.toNat - 1) (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ B.toNat by omega)] at h2
    have hpos : (∑ k ∈ Finset.range (B.toNat + 1),
        if d * triInt (k : ℤ) = n then (k : ℤ).negOnePow * (2 * (k : ℤ) + 1) else 0) =
        coeff n (PowerSeries.expand d hd (PowerSeries.jacobiCubeSeries ℤ)) := by
      rw [← h1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [triInt_ofNat]
      split_ifs
      · rw [coe_negOnePow_int, Int.natAbs_natCast]
      · rfl
    have hneg : (∑ k ∈ Finset.range B.toNat,
        if d * triInt (Int.negSucc k) = n then
          (Int.negSucc k).negOnePow * (2 * Int.negSucc k + 1) else 0) =
        coeff n (PowerSeries.expand d hd (PowerSeries.jacobiCubeSeries ℤ)) := by
      rw [← h2]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [triInt_negSucc]
      split_ifs
      · rw [coe_negOnePow_int, Int.natAbs_negSucc, Int.negSucc_eq, pow_succ]
        ring
      · rfl
    rw [hpos, hneg, two_mul]
  intro M hM
  by_cases hdvd : d ∣ n
  · obtain ⟨q, rfl⟩ := hdvd
    rw [coeff_expand_mul, coeff_jacobiCubeSeries]
    dsimp only
    set k0 := (Nat.sqrt (8 * q + 1) - 1) / 2
    by_cases htri : k0 * (k0 + 1) / 2 = q
    · simp only [htri, ↓reduceIte]
      have hk0_le : k0 ≤ M := by
        have hk0q : k0 ≤ q := by
          rcases k0 with _ | m
          · exact Nat.zero_le q
          · have := two_mul_tri_nat (m + 1); nlinarith
        have hqd : q ≤ d * q := Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero hd)
        omega
      rw [Finset.sum_eq_single k0]
      · simp [htri]
      · intro k _ hk
        simp only [ite_eq_right_iff, mul_eq_zero, pow_eq_zero_iff', neg_eq_zero, one_ne_zero,
          ne_eq, false_and, false_or]
        intro hkd
        have hkq : k * (k + 1) / 2 = q := Nat.mul_left_cancel (Nat.pos_of_ne_zero hd) hkd
        have hsqrt : (Nat.sqrt (8 * (k * (k + 1) / 2) + 1) - 1) / 2 = k := by
          have he : 8 * (k * (k + 1) / 2) + 1 = (2 * k + 1) * (2 * k + 1) := by
            have := two_mul_tri_nat k; linarith
          rw [he, Nat.sqrt_eq]; omega
        rw [hkq] at hsqrt
        exact absurd hsqrt hk.symm
      · intro hk0; exact absurd (Finset.mem_range.mpr (by omega)) hk0
    · simp only [htri, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hkd ↦ absurd ?_ htri
      have hkq : k * (k + 1) / 2 = q := Nat.mul_left_cancel (Nat.pos_of_ne_zero hd) hkd
      have hsqrt : (Nat.sqrt (8 * (k * (k + 1) / 2) + 1) - 1) / 2 = k := by
        have he : 8 * (k * (k + 1) / 2) + 1 = (2 * k + 1) * (2 * k + 1) := by
          have := two_mul_tri_nat k; linarith
        rw [he, Nat.sqrt_eq]; omega
      rw [hkq] at hsqrt
      change k0 = k at hsqrt
      rw [hsqrt, hkq]
  · rw [coeff_expand_of_not_dvd d hd _ hdvd]
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨_, h.symm⟩ hdvd

private lemma coeff_mul_bilateral_int {F G : ℤ⟦X⟧} {e₁ e₂ : ℤ → ℕ} {c₁ c₂ : ℤ → ℤ}
    {n : ℕ} {B : ℤ}
    (hF : ∀ m ≤ n, coeff m F = ∑ a ∈ Finset.Icc (-B) B, if e₁ a = m then c₁ a else 0)
    (hG : ∀ m ≤ n, coeff m G = ∑ b ∈ Finset.Icc (-B) B, if e₂ b = m then c₂ b else 0) :
    coeff n (F * G) =
      ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
        if e₁ p.1 + e₂ p.2 = n then c₁ p.1 * c₂ p.2 else 0 := by
  rw [PowerSeries.coeff_mul, Finset.sum_product]
  have hstep : ∀ ij ∈ Finset.antidiagonal n,
      coeff ij.1 F * coeff ij.2 G =
        ∑ a ∈ Finset.Icc (-B) B, ∑ b ∈ Finset.Icc (-B) B,
          (if e₁ a = ij.1 then c₁ a else 0) * (if e₂ b = ij.2 then c₂ b else 0) := by
    intro ij hij
    rw [Finset.mem_antidiagonal] at hij
    rw [hF ij.1 (by omega), hG ij.2 (by omega), Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases he : e₁ a + e₂ b = n
  · simp only [he, ↓reduceIte]
    rw [Finset.sum_eq_single (e₁ a, e₂ b)]
    · simp
    · intro ij _ hij
      by_cases h1 : e₁ a = ij.1
      · by_cases h2 : e₂ b = ij.2
        · exact absurd (Prod.ext h1.symm h2.symm) hij
        · simp [h2]
      · simp [h1]
    · intro hmem
      exact absurd (Finset.mem_antidiagonal.mpr he) hmem
  · simp only [he, ↓reduceIte]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    by_cases h1 : e₁ a = ij.1
    · have h2 : e₂ b ≠ ij.2 := by omega
      simp [h2]
    · simp [h1]

/-! ### Quadratic Form Bijection $(x, y) \mapsto (x + 3y, \pm(x - y))$ and Theta Identities -/

private lemma sum_Icc_neg_eq_zero {B : ℤ} (f : ℤ → ℤ) (hf : ∀ m : ℤ, f (-m) = -f m) :
    (∑ m ∈ Finset.Icc (-B) B, f m) = 0 := by
  have hneg : (∑ m ∈ Finset.Icc (-B) B, f (-m)) = ∑ m ∈ Finset.Icc (-B) B, f m :=
    Finset.sum_nbij' Neg.neg Neg.neg
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
      (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
      (fun m _ ↦ neg_neg m)
      (fun m _ ↦ neg_neg m)
      (fun _ _ ↦ rfl)
  have hsum : (∑ m ∈ Finset.Icc (-B) B, f m) = -(∑ m ∈ Finset.Icc (-B) B, f m) := by
    calc (∑ m ∈ Finset.Icc (-B) B, f m)
        = ∑ m ∈ Finset.Icc (-B) B, f (-m) := hneg.symm
      _ = ∑ m ∈ Finset.Icc (-B) B, (-f m) := Finset.sum_congr rfl fun m _ ↦ hf m
      _ = -(∑ m ∈ Finset.Icc (-B) B, f m) := by rw [Finset.sum_neg_distrib]
  omega

private def oddPairToParam (p : ℤ × ℤ) : Bool × Bool × ℤ × ℤ :=
  let u := 2 * p.1 + 1
  let v := 2 * p.2 + 1
  let s := !decide ((u - v) % 4 = 0)
  let x := if s then (u - 3 * v) / 4 else (u + 3 * v) / 4
  let y := if s then (u + v) / 4 else (u - v) / 4
  let t := decide (y % 2 = 0)
  let m := if t then y / 2 else x / 2
  let k := if t then (x - 1) / 2 else (y - 1) / 2
  (s, t, m, k)

private def paramToOddPair (q : Bool × Bool × ℤ × ℤ) : ℤ × ℤ :=
  let s := q.1
  let t := q.2.1
  let m := q.2.2.1
  let k := q.2.2.2
  let x := if t then 2 * k + 1 else 2 * m
  let y := if t then 2 * m else 2 * k + 1
  let u := x + 3 * y
  let v := if s then y - x else x - y
  ((u - 1) / 2, (v - 1) / 2)

private lemma oddPairToParam_left_inv (p : ℤ × ℤ) : paramToOddPair (oddPairToParam p) = p := by
  rcases p with ⟨a, b⟩
  dsimp only [oddPairToParam, paramToOddPair]
  set u := 2 * a + 1
  set v := 2 * b + 1
  by_cases h4 : (u - v) % 4 = 0
  · simp only [h4, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set x := (u + 3 * v) / 4
    set y := (u - v) / 4
    have hx4 : 4 * x = u + 3 * v := by omega
    have hy4 : 4 * y = u - v := by omega
    by_cases hy2 : y % 2 = 0
    · simp only [hy2, decide_true, ↓reduceIte]
      have hx_odd : (x - 1) / 2 * 2 + 1 = x := by omega
      have hy_even : y / 2 * 2 = y := by omega
      ext <;> dsimp only <;> omega
    · simp only [hy2, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hx_even : x / 2 * 2 = x := by omega
      have hy_odd : (y - 1) / 2 * 2 + 1 = y := by omega
      ext <;> dsimp only <;> omega
  · simp only [h4, decide_false, Bool.not_false, ↓reduceIte]
    set x := (u - 3 * v) / 4
    set y := (u + v) / 4
    have hx4 : 4 * x = u - 3 * v := by omega
    have hy4 : 4 * y = u + v := by omega
    by_cases hy2 : y % 2 = 0
    · simp only [hy2, decide_true, ↓reduceIte]
      have hx_odd : (x - 1) / 2 * 2 + 1 = x := by omega
      have hy_even : y / 2 * 2 = y := by omega
      ext <;> dsimp only <;> omega
    · simp only [hy2, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hx_even : x / 2 * 2 = x := by omega
      have hy_odd : (y - 1) / 2 * 2 + 1 = y := by omega
      ext <;> dsimp only <;> omega

private lemma oddPairToParam_right_inv (q : Bool × Bool × ℤ × ℤ) :
    oddPairToParam (paramToOddPair q) = q := by
  rcases q with ⟨s, t, m, k⟩
  dsimp only [paramToOddPair, oddPairToParam]
  cases s <;> cases t <;> simp only [ite_true, ite_false, Bool.false_eq_true]
  · have hu0 : (2 * m + 3 * (2 * k + 1) - 1) / 2 = m + 3 * k + 1 := by omega
    have hv0 : (2 * m - (2 * k + 1) - 1) / 2 = m - k - 1 := by omega
    rw [hu0, hv0]
    have hmod : (2 * (m + 3 * k + 1) + 1 - (2 * (m - k - 1) + 1)) % 4 = 0 := by omega
    simp only [hmod, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hy0 : (2 * (m + 3 * k + 1) + 1 - (2 * (m - k - 1) + 1)) / 4 = 2 * k + 1 := by omega
    have hx0 : (2 * (m + 3 * k + 1) + 1 + 3 * (2 * (m - k - 1) + 1)) / 4 = 2 * m := by omega
    rw [hy0, hx0]
    have hy2 : ¬((2 * k + 1) % 2 = 0) := by omega
    simp only [hy2, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by simp only; omega) (by simp only; omega)))
  · have hu0 : (2 * k + 1 + 3 * (2 * m) - 1) / 2 = k + 3 * m := by omega
    have hv0 : (2 * k + 1 - 2 * m - 1) / 2 = k - m := by omega
    rw [hu0, hv0]
    have hmod : (2 * (k + 3 * m) + 1 - (2 * (k - m) + 1)) % 4 = 0 := by omega
    simp only [hmod, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hy0 : (2 * (k + 3 * m) + 1 - (2 * (k - m) + 1)) / 4 = 2 * m := by omega
    have hx0 : (2 * (k + 3 * m) + 1 + 3 * (2 * (k - m) + 1)) / 4 = 2 * k + 1 := by omega
    rw [hy0, hx0]
    have hy2 : (2 * m) % 2 = 0 := by omega
    simp only [hy2, decide_true, ↓reduceIte]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by simp only; omega) (by simp only; omega)))
  · have hu0 : (2 * m + 3 * (2 * k + 1) - 1) / 2 = m + 3 * k + 1 := by omega
    have hv0 : (2 * k + 1 - 2 * m - 1) / 2 = k - m := by omega
    rw [hu0, hv0]
    have hmod : ¬((2 * (m + 3 * k + 1) + 1 - (2 * (k - m) + 1)) % 4 = 0) := by omega
    simp only [hmod, decide_false, Bool.not_false, ↓reduceIte]
    have hy0 : (2 * (m + 3 * k + 1) + 1 + (2 * (k - m) + 1)) / 4 = 2 * k + 1 := by omega
    have hx0 : (2 * (m + 3 * k + 1) + 1 - 3 * (2 * (k - m) + 1)) / 4 = 2 * m := by omega
    rw [hy0, hx0]
    have hy2 : ¬((2 * k + 1) % 2 = 0) := by omega
    simp only [hy2, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by simp only; omega) (by simp only; omega)))
  · have hu0 : (2 * k + 1 + 3 * (2 * m) - 1) / 2 = k + 3 * m := by omega
    have hv0 : (2 * m - (2 * k + 1) - 1) / 2 = m - k - 1 := by omega
    rw [hu0, hv0]
    have hmod : ¬((2 * (k + 3 * m) + 1 - (2 * (m - k - 1) + 1)) % 4 = 0) := by omega
    simp only [hmod, decide_false, Bool.not_false, ↓reduceIte]
    have hy0 : (2 * (k + 3 * m) + 1 + (2 * (m - k - 1) + 1)) / 4 = 2 * m := by omega
    have hx0 : (2 * (k + 3 * m) + 1 - 3 * (2 * (m - k - 1) + 1)) / 4 = 2 * k + 1 := by omega
    rw [hy0, hx0]
    have hy2 : (2 * m) % 2 = 0 := by omega
    simp only [hy2, decide_true, ↓reduceIte]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by simp only; omega) (by simp only; omega)))

private lemma paramToOddPair_energy (q : Bool × Bool × ℤ × ℤ) (n : ℕ) :
    triInt (paramToOddPair q).1 + 3 * triInt (paramToOddPair q).2 = n ↔
      if q.2.1 then 4 * triInt q.2.2.2 + 6 * q.2.2.1.natAbs ^ 2 = n
      else 1 ≤ n ∧ 2 * q.2.2.1.natAbs ^ 2 + 12 * triInt q.2.2.2 = n - 1 := by
  rcases q with ⟨s, t, m, k⟩
  dsimp only [paramToOddPair]
  have ha_id : 2 * (triInt (paramToOddPair (s, t, m, k)).1 : ℤ) =
      (paramToOddPair (s, t, m, k)).1 * ((paramToOddPair (s, t, m, k)).1 + 1) := two_mul_triInt _
  have hb_id : 2 * (triInt (paramToOddPair (s, t, m, k)).2 : ℤ) =
      (paramToOddPair (s, t, m, k)).2 * ((paramToOddPair (s, t, m, k)).2 + 1) := two_mul_triInt _
  have hk_id : 2 * (triInt k : ℤ) = k * (k + 1) := two_mul_triInt k
  dsimp only [paramToOddPair] at ha_id hb_id
  cases t <;> cases s <;> simp only [↓reduceIte, Bool.false_eq_true] at ha_id hb_id ⊢
  · have hu : ((2 * m + 3 * (2 * k + 1) - 1) / 2) = m + 3 * k + 1 := by omega
    have hv : ((2 * m - (2 * k + 1) - 1) / 2) = m - k - 1 := by omega
    rw [hu] at ha_id
    rw [hv] at hb_id
    have hm_sq : |m| ^ 2 = m ^ 2 := sq_abs m
    have hnonneg : (0 : ℤ) ≤ m ^ 2 ∧ (0 : ℤ) ≤ triInt k := ⟨sq_nonneg m, Nat.cast_nonneg _⟩
    constructor
    · intro h
      rw [hu, hv] at h
      have h' : (triInt (m + 3 * k + 1) : ℤ) + 3 * (triInt (m - k - 1) : ℤ) = (n : ℤ) := by
        exact_mod_cast h
      have hn1 : (1 : ℤ) ≤ (n : ℤ) := by linarith
      have hn1_nat : 1 ≤ n := Int.ofNat_le.mp hn1
      refine ⟨hn1_nat, ?_⟩
      zify [hn1_nat]
      linarith
    · rintro ⟨hn1, h⟩
      zify [hn1] at h ⊢
      rw [hu, hv]
      linarith
  · have hu : ((2 * m + 3 * (2 * k + 1) - 1) / 2) = m + 3 * k + 1 := by omega
    have hv : ((2 * k + 1 - 2 * m - 1) / 2) = k - m := by omega
    rw [hu] at ha_id
    rw [hv] at hb_id
    have hm_sq : |m| ^ 2 = m ^ 2 := sq_abs m
    have hnonneg : (0 : ℤ) ≤ m ^ 2 ∧ (0 : ℤ) ≤ triInt k := ⟨sq_nonneg m, Nat.cast_nonneg _⟩
    constructor
    · intro h
      rw [hu, hv] at h
      have h' : (triInt (m + 3 * k + 1) : ℤ) + 3 * (triInt (k - m) : ℤ) = (n : ℤ) := by
        exact_mod_cast h
      have hn1 : (1 : ℤ) ≤ (n : ℤ) := by linarith
      have hn1_nat : 1 ≤ n := Int.ofNat_le.mp hn1
      refine ⟨hn1_nat, ?_⟩
      zify [hn1_nat]
      linarith
    · rintro ⟨hn1, h⟩
      zify [hn1] at h ⊢
      rw [hu, hv]
      linarith
  · have hu : ((2 * k + 1 + 3 * (2 * m) - 1) / 2) = k + 3 * m := by omega
    have hv : ((2 * k + 1 - 2 * m - 1) / 2) = k - m := by omega
    rw [hu] at ha_id
    rw [hv] at hb_id
    zify
    rw [hu, hv]
    have hm_sq : |m| ^ 2 = m ^ 2 := sq_abs m
    constructor <;> intro h <;> linarith
  · have hu : ((2 * k + 1 + 3 * (2 * m) - 1) / 2) = k + 3 * m := by omega
    have hv : ((2 * m - (2 * k + 1) - 1) / 2) = m - k - 1 := by omega
    rw [hu] at ha_id
    rw [hv] at hb_id
    zify
    rw [hu, hv]
    have hm_sq : |m| ^ 2 = m ^ 2 := sq_abs m
    constructor <;> intro h <;> linarith

private lemma oddPairToParam_mem_box {p : ℤ × ℤ} {n : ℕ} {B : ℤ}
    (hp : triInt p.1 + 3 * triInt p.2 = n) (hB : 2 * (n : ℤ) + 4 ≤ B) :
    (oddPairToParam p).2.2.1 ∈ Finset.Icc (-B) B ∧
      (oddPairToParam p).2.2.2 ∈ Finset.Icc (-B) B := by
  have he := (paramToOddPair_energy (oddPairToParam p) n).mp
    (by rw [oddPairToParam_left_inv]; exact hp)
  have hn1 : (n : ℤ) + 1 ≤ B := by omega
  cases ht : (oddPairToParam p).2.1
  · simp only [ht, Bool.false_eq_true, ↓reduceIte] at he
    rcases he with ⟨_, he⟩
    exact ⟨sq_mem_Icc (d := 1) le_rfl (by omega) hn1, triInt_mem_Icc (by omega) hn1⟩
  · simp only [ht, ↓reduceIte] at he
    exact ⟨sq_mem_Icc (d := 1) le_rfl (by omega) hn1, triInt_mem_Icc (by omega) hn1⟩

private lemma paramToOddPair_mem_box {q : Bool × Bool × ℤ × ℤ} {n : ℕ} {B : ℤ}
    (hq : if q.2.1 then 4 * triInt q.2.2.2 + 6 * q.2.2.1.natAbs ^ 2 = n
      else 1 ≤ n ∧ 2 * q.2.2.1.natAbs ^ 2 + 12 * triInt q.2.2.2 = n - 1)
    (hB : 2 * (n : ℤ) + 4 ≤ B) :
    (paramToOddPair q).1 ∈ Finset.Icc (-B) B ∧ (paramToOddPair q).2 ∈ Finset.Icc (-B) B := by
  have he := (paramToOddPair_energy q n).mpr hq
  have hn1 : (n : ℤ) + 1 ≤ B := by omega
  exact ⟨triInt_mem_Icc (by omega) hn1, triInt_mem_Icc (by omega) hn1⟩

private lemma bilateral_weight_sum (w : ℤ × ℤ → ℤ) (n : ℕ) {B : ℤ} (hB : 2 * (n : ℤ) + 4 ≤ B) :
    (∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
      if triInt p.1 + 3 * triInt p.2 = n then w p else 0) =
    (∑ s : Bool, ∑ m ∈ Finset.Icc (-B) B, ∑ k ∈ Finset.Icc (-B) B,
      if 4 * triInt k + 6 * m.natAbs ^ 2 = n then w (paramToOddPair (s, true, m, k)) else 0) +
    if 1 ≤ n then
      ∑ s : Bool, ∑ m ∈ Finset.Icc (-B) B, ∑ k ∈ Finset.Icc (-B) B,
        if 2 * m.natAbs ^ 2 + 12 * triInt k = n - 1 then
          w (paramToOddPair (s, false, m, k))
        else 0
    else 0 := by
  let S_lhs := (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter
    fun p ↦ triInt p.1 + 3 * triInt p.2 = n
  let Q_all := (Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool) ×ˢ
    Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B
  let S_rhs := Q_all.filter fun q ↦
    if q.2.1 then 4 * triInt q.2.2.2 + 6 * q.2.2.1.natAbs ^ 2 = n
    else 1 ≤ n ∧ 2 * q.2.2.1.natAbs ^ 2 + 12 * triInt q.2.2.2 = n - 1
  have hbij : ∑ p ∈ S_lhs, w p = ∑ q ∈ S_rhs, w (paramToOddPair q) := by
    refine Finset.sum_nbij' oddPairToParam paramToOddPair ?_ ?_
      (fun p _ ↦ oddPairToParam_left_inv p)
      (fun q _ ↦ oddPairToParam_right_inv q)
      (fun p _ ↦ by rw [oddPairToParam_left_inv])
    · intro p hp
      simp only [S_lhs, Finset.mem_filter, Finset.mem_product] at hp
      have hm := oddPairToParam_mem_box hp.2 hB
      have he := (paramToOddPair_energy (oddPairToParam p) n).mp
        (by rw [oddPairToParam_left_inv]; exact hp.2)
      simp only [S_rhs, Q_all, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨⟨hm.1, hm.2⟩, he⟩
    · intro q hq
      simp only [S_rhs, Q_all, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        at hq
      have hm := paramToOddPair_mem_box hq.2 hB
      have he := (paramToOddPair_energy q n).mpr hq.2
      simp only [S_lhs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hm.1, hm.2⟩, he⟩
  rw [← Finset.sum_filter, hbij, Finset.sum_filter]
  simp only [Q_all, Finset.sum_product, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  split_ifs with hn1
  · simp only [hn1, true_and]
    ring
  · simp only [hn1, false_and, ↓reduceIte, Finset.sum_const_zero, add_zero]

private lemma weight_one_true (s : Bool) (m k : ℤ) :
    (paramToOddPair (s, true, m, k)).1.negOnePow * (2 * (paramToOddPair (s, true, m, k)).1 + 1) =
      (k.negOnePow * (2 * k + 1)) * m.negOnePow + 6 * k.negOnePow * (m.negOnePow * m) := by
  simp only [paramToOddPair, ↓reduceIte]
  have hu : (2 * k + 1 + 3 * (2 * m) - 1) / 2 = k + 3 * m := by omega
  rw [hu, Int.negOnePow_add, show (3 * m).negOnePow = m.negOnePow from by
    rw [Int.negOnePow_eq_iff]; exact ⟨m, by ring⟩]
  have h1 : (2 * (k + 3 * m) + 1) = (2 * k + 1) + 6 * m := by ring
  rw [h1]
  push_cast
  ring

private lemma weight_one_false (s : Bool) (m k : ℤ) :
    (paramToOddPair (s, false, m, k)).1.negOnePow * (2 * (paramToOddPair (s, false, m, k)).1 + 1) =
      -(m.negOnePow * (2 * m)) * k.negOnePow - 3 * m.negOnePow * (k.negOnePow * (2 * k + 1)) := by
  simp only [paramToOddPair, Bool.false_eq_true, ↓reduceIte]
  have hu : (2 * m + 3 * (2 * k + 1) - 1) / 2 = m + 3 * k + 1 := by omega
  rw [hu, Int.negOnePow_add, Int.negOnePow_add, Int.negOnePow_one,
    show (3 * k).negOnePow = k.negOnePow from by rw [Int.negOnePow_eq_iff]; exact ⟨k, by ring⟩]
  have h1 : (2 * (m + 3 * k + 1) + 1) = 2 * m + 3 * (2 * k + 1) := by ring
  rw [h1]
  push_cast
  ring

private lemma weight_two_true (s : Bool) (m k : ℤ) :
    (paramToOddPair (s, true, m, k)).2.negOnePow * (2 * (paramToOddPair (s, true, m, k)).2 + 1) =
      (k.negOnePow * (2 * k + 1)) * m.negOnePow - 2 * k.negOnePow * (m.negOnePow * m) := by
  cases s <;> simp only [paramToOddPair, ↓reduceIte, Bool.false_eq_true]
  · have hv : (2 * k + 1 - 2 * m - 1) / 2 = k - m := by omega
    rw [hv, sub_eq_add_neg, Int.negOnePow_add]
    have h1 : 2 * (k + -m) + 1 = (2 * k + 1) - 2 * m := by ring
    rw [h1]
    simp only [Units.val_mul, coe_negOnePow_int, Int.natAbs_neg]
    ring
  · have hv : (2 * m - (2 * k + 1) - 1) / 2 = m - k - 1 := by omega
    rw [hv, show m - k - 1 = -1 + (-k + m) by omega, Int.negOnePow_add, Int.negOnePow_add,
      show (-1 : ℤ).negOnePow = -1 from rfl]
    have h1 : 2 * (-1 + (-k + m)) + 1 = -(2 * k + 1) + 2 * m := by ring
    rw [h1]
    simp only [Units.val_mul, Units.val_neg, Units.val_one, coe_negOnePow_int, Int.natAbs_neg]
    ring

private lemma weight_two_false (s : Bool) (m k : ℤ) :
    (paramToOddPair (s, false, m, k)).2.negOnePow * (2 * (paramToOddPair (s, false, m, k)).2 + 1) =
      -(m.negOnePow * (2 * m)) * k.negOnePow + m.negOnePow * (k.negOnePow * (2 * k + 1)) := by
  cases s <;> simp only [paramToOddPair, ↓reduceIte, Bool.false_eq_true]
  · have hv : (2 * m - (2 * k + 1) - 1) / 2 = m - k - 1 := by omega
    rw [hv, show m - k - 1 = -1 + (m + -k) by omega, Int.negOnePow_add, Int.negOnePow_add,
      show (-1 : ℤ).negOnePow = -1 from rfl]
    have h1 : 2 * (-1 + (m + -k)) + 1 = 2 * m - (2 * k + 1) := by ring
    rw [h1]
    simp only [Units.val_mul, Units.val_neg, Units.val_one, coe_negOnePow_int, Int.natAbs_neg]
    ring
  · have hv : (2 * k + 1 - 2 * m - 1) / 2 = k - m := by omega
    rw [hv, sub_eq_add_neg, Int.negOnePow_add]
    have h1 : 2 * (k + -m) + 1 = (2 * k + 1) - 2 * m := by ring
    rw [h1]
    simp only [Units.val_mul, coe_negOnePow_int, Int.natAbs_neg]
    ring

private lemma coeff_two_mul_int (m : ℕ) (f : ℤ⟦X⟧) : coeff m (2 * f) = 2 * coeff m f := by
  rw [two_mul, map_add, two_mul]

private lemma coeff_four_mul_int (m : ℕ) (f : ℤ⟦X⟧) : coeff m (4 * f) = 4 * coeff m f := by
  rw [show (4 : ℤ⟦X⟧) * f = 2 * (2 * f) by ring, coeff_two_mul_int, coeff_two_mul_int]
  ring

private lemma fSeries_one_cube_mul_psi_three_int :
    fSeries 1 ℤ ^ 3 * PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.ramanujanPsi ℤ) =
      fSeries 4 ℤ ^ 3 *
          PowerSeries.expand 6 (NeZero.ne 6)
            (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) -
        3 * PowerSeries.X *
          PowerSeries.expand 2 (NeZero.ne 2)
            (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) *
          fSeries 12 ℤ ^ 3 := by
  ext n
  set B : ℤ := 2 * (n : ℤ) + 4
  have hB : 2 * (n : ℤ) + 4 ≤ B := le_rfl
  have hlhs : 4 * coeff n
      (fSeries 1 ℤ ^ 3 * PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.ramanujanPsi ℤ)) =
      ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
        if triInt p.1 + 3 * triInt p.2 = n then p.1.negOnePow * (2 * p.1 + 1) else 0 := by
    have hmul := coeff_mul_bilateral_int (F := 2 * fSeries 1 ℤ ^ 3)
      (G := 2 * PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.ramanujanPsi ℤ))
      (e₁ := triInt) (e₂ := fun b ↦ 3 * triInt b)
      (c₁ := fun a ↦ a.negOnePow * (2 * a + 1)) (c₂ := fun _ ↦ 1) (n := n) (B := B)
      (fun m hm ↦ by
        rw [coeff_two_mul_int]
        have h := two_mul_coeff_fSeries_cube_int 1 m (B := B) (by omega)
        simp only [one_mul] at h
        exact h)
      (fun m hm ↦ by
        rw [coeff_two_mul_int]
        exact two_mul_coeff_expand_ramanujanPsi_int (NeZero.ne 3) m (B := B) (by omega))
    have h4 : 4 * coeff n
        (fSeries 1 ℤ ^ 3 * PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.ramanujanPsi ℤ)) =
        coeff n ((2 * fSeries 1 ℤ ^ 3) *
          (2 * PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.ramanujanPsi ℤ))) := by
      have : (2 * fSeries 1 ℤ ^ 3) *
          (2 * PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.ramanujanPsi ℤ)) =
          4 * (fSeries 1 ℤ ^ 3 *
            PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.ramanujanPsi ℤ)) := by
        ring
      rw [this, coeff_four_mul_int]
    rw [h4, hmul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> ring
  have hwt := bilateral_weight_sum (fun p ↦ p.1.negOnePow * (2 * p.1 + 1)) n hB
  rw [← hlhs] at hwt
  have ht1 : (∑ s : Bool, ∑ m ∈ Finset.Icc (-B) B, ∑ k ∈ Finset.Icc (-B) B,
      if 4 * triInt k + 6 * m.natAbs ^ 2 = n then
        (paramToOddPair (s, true, m, k)).1.negOnePow *
          (2 * (paramToOddPair (s, true, m, k)).1 + 1)
      else 0) =
      4 * coeff n (fSeries 4 ℤ ^ 3 *
        PowerSeries.expand 6 (NeZero.ne 6)
          (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ))) := by
    simp only [weight_one_true, Fintype.sum_bool]
    have hinner : ∀ m ∈ Finset.Icc (-B) B,
        (∑ k ∈ Finset.Icc (-B) B,
          if 4 * triInt k + 6 * m.natAbs ^ 2 = n then
            (k.negOnePow * (2 * k + 1)) * m.negOnePow + 6 * k.negOnePow * (m.negOnePow * m)
          else 0) =
        (∑ k ∈ Finset.Icc (-B) B,
          if 4 * triInt k + 6 * m.natAbs ^ 2 = n then
            (k.negOnePow * (2 * k + 1)) * m.negOnePow
          else 0) +
        (∑ k ∈ Finset.Icc (-B) B,
          if 4 * triInt k + 6 * m.natAbs ^ 2 = n then
            6 * k.negOnePow * (m.negOnePow * m)
          else 0) := by
      intro m _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    simp only [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
    have hvanish : (∑ m ∈ Finset.Icc (-B) B, ∑ k ∈ Finset.Icc (-B) B,
        if 4 * triInt k + 6 * m.natAbs ^ 2 = n then
          6 * k.negOnePow * (m.negOnePow * m)
        else 0) = 0 := by
      refine sum_Icc_neg_eq_zero _ fun m ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Int.natAbs_neg, Int.negOnePow_neg]
      split_ifs <;> ring
    rw [hvanish, add_zero]
    have hmul := coeff_mul_bilateral_int (F := 2 * fSeries 4 ℤ ^ 3)
      (G := PowerSeries.expand 6 (NeZero.ne 6)
        (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)))
      (e₁ := fun k ↦ 4 * triInt k) (e₂ := fun m ↦ 6 * m.natAbs ^ 2)
      (c₁ := fun k ↦ k.negOnePow * (2 * k + 1)) (c₂ := fun m ↦ m.negOnePow)
      (n := n) (B := B)
      (fun r hr ↦ by
        rw [coeff_two_mul_int]
        exact two_mul_coeff_fSeries_cube_int 4 r (B := B) (by omega))
      (fun r hr ↦ coeff_expand_rescale_ramanujanPhi_int (NeZero.ne 6) r (B := B) (by omega))
    have h2 : 2 * coeff n (fSeries 4 ℤ ^ 3 *
        PowerSeries.expand 6 (NeZero.ne 6)
          (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ))) =
        coeff n ((2 * fSeries 4 ℤ ^ 3) *
          PowerSeries.expand 6 (NeZero.ne 6)
            (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ))) := by
      have : (2 * fSeries 4 ℤ ^ 3) *
          PowerSeries.expand 6 (NeZero.ne 6)
            (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) =
          2 * (fSeries 4 ℤ ^ 3 * PowerSeries.expand 6 (NeZero.ne 6)
            (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ))) := by ring
      rw [this, coeff_two_mul_int]
    rw [← h2, Finset.sum_product, Finset.sum_comm] at hmul
    linarith
  have ht0 : (if 1 ≤ n then
      ∑ s : Bool, ∑ m ∈ Finset.Icc (-B) B, ∑ k ∈ Finset.Icc (-B) B,
        if 2 * m.natAbs ^ 2 + 12 * triInt k = n - 1 then
          (paramToOddPair (s, false, m, k)).1.negOnePow *
            (2 * (paramToOddPair (s, false, m, k)).1 + 1)
        else 0
    else 0) =
      -12 * coeff n (PowerSeries.X *
        PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) *
        fSeries 12 ℤ ^ 3) := by
    rw [mul_assoc, ← pow_one (PowerSeries.X : ℤ⟦X⟧), coeff_X_pow_mul']
    split_ifs with hn1
    · simp only [weight_one_false, Fintype.sum_bool]
      have hinner : ∀ m ∈ Finset.Icc (-B) B,
          (∑ k ∈ Finset.Icc (-B) B,
            if 2 * m.natAbs ^ 2 + 12 * triInt k = n - 1 then
              -(m.negOnePow * (2 * m)) * k.negOnePow - 3 * m.negOnePow * (k.negOnePow * (2 * k + 1))
            else 0) =
          (∑ k ∈ Finset.Icc (-B) B,
            if 2 * m.natAbs ^ 2 + 12 * triInt k = n - 1 then
              -(m.negOnePow * (2 * m)) * k.negOnePow
            else 0) +
          (∑ k ∈ Finset.Icc (-B) B,
            if 2 * m.natAbs ^ 2 + 12 * triInt k = n - 1 then
              -3 * m.negOnePow * (k.negOnePow * (2 * k + 1))
            else 0) := by
        intro m _
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> ring
      simp only [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
      have hvanish : (∑ m ∈ Finset.Icc (-B) B, ∑ k ∈ Finset.Icc (-B) B,
          if 2 * m.natAbs ^ 2 + 12 * triInt k = n - 1 then
            -(m.negOnePow * (2 * m)) * k.negOnePow
          else 0) = 0 := by
        refine sum_Icc_neg_eq_zero _ fun m ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Int.natAbs_neg, Int.negOnePow_neg]
        split_ifs <;> ring
      rw [hvanish, zero_add]
      have hmul := coeff_mul_bilateral_int
        (F := PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)))
        (G := 2 * fSeries 12 ℤ ^ 3)
        (e₁ := fun m ↦ 2 * m.natAbs ^ 2) (e₂ := fun k ↦ 12 * triInt k)
        (c₁ := fun m ↦ m.negOnePow) (c₂ := fun k ↦ k.negOnePow * (2 * k + 1))
        (n := n - 1) (B := B)
        (fun r hr ↦ coeff_expand_rescale_ramanujanPhi_int (NeZero.ne 2) r (B := B) (by omega))
        (fun r hr ↦ by
          rw [coeff_two_mul_int]
          exact two_mul_coeff_fSeries_cube_int 12 r (B := B) (by omega))
      have h2 : 2 * coeff (n - 1) (PowerSeries.expand 2 (NeZero.ne 2)
            (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) * fSeries 12 ℤ ^ 3) =
          coeff (n - 1) (PowerSeries.expand 2 (NeZero.ne 2)
            (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) *
              (2 * fSeries 12 ℤ ^ 3)) := by
        have : PowerSeries.expand 2 (NeZero.ne 2)
              (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) *
                (2 * fSeries 12 ℤ ^ 3) =
            2 * (PowerSeries.expand 2 (NeZero.ne 2)
              (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) * fSeries 12 ℤ ^ 3) := by
          ring
        rw [this, coeff_two_mul_int]
      rw [← h2, Finset.sum_product] at hmul
      have hsum3 : (∑ m ∈ Finset.Icc (-B) B, ∑ k ∈ Finset.Icc (-B) B,
          if 2 * m.natAbs ^ 2 + 12 * triInt k = n - 1 then
            -3 * m.negOnePow * (k.negOnePow * (2 * k + 1))
          else 0) =
          -3 * ∑ m ∈ Finset.Icc (-B) B, ∑ k ∈ Finset.Icc (-B) B,
            if 2 * m.natAbs ^ 2 + 12 * triInt k = n - 1 then
              m.negOnePow * (k.negOnePow * (2 * k + 1))
            else 0 := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> ring
      rw [hsum3]
      linarith
    · simp
  rw [ht1, ht0] at hwt
  have h3 : coeff n (3 * PowerSeries.X *
      PowerSeries.expand 2 (NeZero.ne 2)
        (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) *
      fSeries 12 ℤ ^ 3) =
      3 * coeff n (PowerSeries.X *
        PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) *
        fSeries 12 ℤ ^ 3) := by
    have : 3 * PowerSeries.X *
        PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) *
        fSeries 12 ℤ ^ 3 =
        2 * (PowerSeries.X *
          PowerSeries.expand 2 (NeZero.ne 2)
            (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) *
          fSeries 12 ℤ ^ 3) +
        (PowerSeries.X *
          PowerSeries.expand 2 (NeZero.ne 2)
            (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) *
          fSeries 12 ℤ ^ 3) := by ring
    rw [this, map_add, coeff_two_mul_int]
    ring
  rw [map_sub, h3]
  omega

private lemma psi_one_mul_fSeries_three_cube_int :
    PowerSeries.ramanujanPsi ℤ * fSeries 3 ℤ ^ 3 =
      fSeries 4 ℤ ^ 3 *
          PowerSeries.expand 6 (NeZero.ne 6)
            (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) +
        PowerSeries.X *
          PowerSeries.expand 2 (NeZero.ne 2)
            (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) *
          fSeries 12 ℤ ^ 3 := by
  ext n
  set B : ℤ := 2 * (n : ℤ) + 4
  have hB : 2 * (n : ℤ) + 4 ≤ B := le_rfl
  have hlhs : 4 * coeff n (PowerSeries.ramanujanPsi ℤ * fSeries 3 ℤ ^ 3) =
      ∑ p ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
        if triInt p.1 + 3 * triInt p.2 = n then p.2.negOnePow * (2 * p.2 + 1) else 0 := by
    have hmul := coeff_mul_bilateral_int (F := 2 * PowerSeries.ramanujanPsi ℤ)
      (G := 2 * fSeries 3 ℤ ^ 3)
      (e₁ := triInt) (e₂ := fun b ↦ 3 * triInt b)
      (c₁ := fun _ ↦ 1) (c₂ := fun b ↦ b.negOnePow * (2 * b + 1)) (n := n) (B := B)
      (fun m hm ↦ by
        rw [coeff_two_mul_int]
        have h := two_mul_coeff_expand_ramanujanPsi_int (NeZero.ne 1) m (B := B) (by omega)
        rw [PowerSeries.expand_one_apply] at h
        simp only [one_mul] at h
        exact h)
      (fun m hm ↦ by
        rw [coeff_two_mul_int]
        exact two_mul_coeff_fSeries_cube_int 3 m (B := B) (by omega))
    have h4 : 4 * coeff n (PowerSeries.ramanujanPsi ℤ * fSeries 3 ℤ ^ 3) =
        coeff n ((2 * PowerSeries.ramanujanPsi ℤ) * (2 * fSeries 3 ℤ ^ 3)) := by
      have : (2 * PowerSeries.ramanujanPsi ℤ) * (2 * fSeries 3 ℤ ^ 3) =
          4 * (PowerSeries.ramanujanPsi ℤ * fSeries 3 ℤ ^ 3) := by ring
      rw [this, coeff_four_mul_int]
    rw [h4, hmul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> ring
  have hwt := bilateral_weight_sum (fun p ↦ p.2.negOnePow * (2 * p.2 + 1)) n hB
  rw [← hlhs] at hwt
  have ht1 : (∑ s : Bool, ∑ m ∈ Finset.Icc (-B) B, ∑ k ∈ Finset.Icc (-B) B,
      if 4 * triInt k + 6 * m.natAbs ^ 2 = n then
        (paramToOddPair (s, true, m, k)).2.negOnePow *
          (2 * (paramToOddPair (s, true, m, k)).2 + 1)
      else 0) =
      4 * coeff n (fSeries 4 ℤ ^ 3 *
        PowerSeries.expand 6 (NeZero.ne 6)
          (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ))) := by
    simp only [weight_two_true, Fintype.sum_bool]
    have hinner : ∀ m ∈ Finset.Icc (-B) B,
        (∑ k ∈ Finset.Icc (-B) B,
          if 4 * triInt k + 6 * m.natAbs ^ 2 = n then
            (k.negOnePow * (2 * k + 1)) * m.negOnePow - 2 * k.negOnePow * (m.negOnePow * m)
          else 0) =
        (∑ k ∈ Finset.Icc (-B) B,
          if 4 * triInt k + 6 * m.natAbs ^ 2 = n then
            (k.negOnePow * (2 * k + 1)) * m.negOnePow
          else 0) +
        (∑ k ∈ Finset.Icc (-B) B,
          if 4 * triInt k + 6 * m.natAbs ^ 2 = n then
            -2 * k.negOnePow * (m.negOnePow * m)
          else 0) := by
      intro m _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    simp only [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
    have hvanish : (∑ m ∈ Finset.Icc (-B) B, ∑ k ∈ Finset.Icc (-B) B,
        if 4 * triInt k + 6 * m.natAbs ^ 2 = n then
          -2 * k.negOnePow * (m.negOnePow * m)
        else 0) = 0 := by
      refine sum_Icc_neg_eq_zero _ fun m ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Int.natAbs_neg, Int.negOnePow_neg]
      split_ifs <;> ring
    rw [hvanish, add_zero]
    have hmul := coeff_mul_bilateral_int (F := 2 * fSeries 4 ℤ ^ 3)
      (G := PowerSeries.expand 6 (NeZero.ne 6)
        (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)))
      (e₁ := fun k ↦ 4 * triInt k) (e₂ := fun m ↦ 6 * m.natAbs ^ 2)
      (c₁ := fun k ↦ k.negOnePow * (2 * k + 1)) (c₂ := fun m ↦ m.negOnePow)
      (n := n) (B := B)
      (fun r hr ↦ by
        rw [coeff_two_mul_int]
        exact two_mul_coeff_fSeries_cube_int 4 r (B := B) (by omega))
      (fun r hr ↦ coeff_expand_rescale_ramanujanPhi_int (NeZero.ne 6) r (B := B) (by omega))
    have h2 : 2 * coeff n (fSeries 4 ℤ ^ 3 *
        PowerSeries.expand 6 (NeZero.ne 6)
          (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ))) =
        coeff n ((2 * fSeries 4 ℤ ^ 3) *
          PowerSeries.expand 6 (NeZero.ne 6)
            (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ))) := by
      have : (2 * fSeries 4 ℤ ^ 3) *
          PowerSeries.expand 6 (NeZero.ne 6)
            (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) =
          2 * (fSeries 4 ℤ ^ 3 * PowerSeries.expand 6 (NeZero.ne 6)
            (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ))) := by ring
      rw [this, coeff_two_mul_int]
    rw [← h2, Finset.sum_product, Finset.sum_comm] at hmul
    linarith
  have ht0 : (if 1 ≤ n then
      ∑ s : Bool, ∑ m ∈ Finset.Icc (-B) B, ∑ k ∈ Finset.Icc (-B) B,
        if 2 * m.natAbs ^ 2 + 12 * triInt k = n - 1 then
          (paramToOddPair (s, false, m, k)).2.negOnePow *
            (2 * (paramToOddPair (s, false, m, k)).2 + 1)
        else 0
    else 0) =
      4 * coeff n (PowerSeries.X *
        PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) *
        fSeries 12 ℤ ^ 3) := by
    rw [mul_assoc, ← pow_one (PowerSeries.X : ℤ⟦X⟧), coeff_X_pow_mul']
    split_ifs with hn1
    · simp only [weight_two_false, Fintype.sum_bool]
      have hinner : ∀ m ∈ Finset.Icc (-B) B,
          (∑ k ∈ Finset.Icc (-B) B,
            if 2 * m.natAbs ^ 2 + 12 * triInt k = n - 1 then
              -(m.negOnePow * (2 * m)) * k.negOnePow + m.negOnePow * (k.negOnePow * (2 * k + 1))
            else 0) =
          (∑ k ∈ Finset.Icc (-B) B,
            if 2 * m.natAbs ^ 2 + 12 * triInt k = n - 1 then
              -(m.negOnePow * (2 * m)) * k.negOnePow
            else 0) +
          (∑ k ∈ Finset.Icc (-B) B,
            if 2 * m.natAbs ^ 2 + 12 * triInt k = n - 1 then
              m.negOnePow * (k.negOnePow * (2 * k + 1))
            else 0) := by
        intro m _
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> ring
      simp only [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
      have hvanish : (∑ m ∈ Finset.Icc (-B) B, ∑ k ∈ Finset.Icc (-B) B,
          if 2 * m.natAbs ^ 2 + 12 * triInt k = n - 1 then
            -(m.negOnePow * (2 * m)) * k.negOnePow
          else 0) = 0 := by
        refine sum_Icc_neg_eq_zero _ fun m ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Int.natAbs_neg, Int.negOnePow_neg]
        split_ifs <;> ring
      rw [hvanish, zero_add]
      have hmul := coeff_mul_bilateral_int
        (F := PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)))
        (G := 2 * fSeries 12 ℤ ^ 3)
        (e₁ := fun m ↦ 2 * m.natAbs ^ 2) (e₂ := fun k ↦ 12 * triInt k)
        (c₁ := fun m ↦ m.negOnePow) (c₂ := fun k ↦ k.negOnePow * (2 * k + 1))
        (n := n - 1) (B := B)
        (fun r hr ↦ coeff_expand_rescale_ramanujanPhi_int (NeZero.ne 2) r (B := B) (by omega))
        (fun r hr ↦ by
          rw [coeff_two_mul_int]
          exact two_mul_coeff_fSeries_cube_int 12 r (B := B) (by omega))
      have h2 : 2 * coeff (n - 1) (PowerSeries.expand 2 (NeZero.ne 2)
            (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) * fSeries 12 ℤ ^ 3) =
          coeff (n - 1) (PowerSeries.expand 2 (NeZero.ne 2)
            (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) *
              (2 * fSeries 12 ℤ ^ 3)) := by
        have : PowerSeries.expand 2 (NeZero.ne 2)
              (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) *
                (2 * fSeries 12 ℤ ^ 3) =
            2 * (PowerSeries.expand 2 (NeZero.ne 2)
              (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) * fSeries 12 ℤ ^ 3) := by
          ring
        rw [this, coeff_two_mul_int]
      rw [← h2, Finset.sum_product] at hmul
      linarith
    · simp
  rw [ht1, ht0] at hwt
  rw [map_add]
  omega

/-! ### Converting Theta Series to `fSeries` and `invFSeries` over `ℤ` -/

private lemma ramanujanPsi_eq_fSeries_int :
    PowerSeries.ramanujanPsi ℤ = fSeries 2 ℤ ^ 2 * invFSeries 1 ℤ := by
  have h := PowerSeries.pentagonalSeries_mul_ramanujanPsi (R := ℤ)
  rw [← fSeries_def 2, ← fSeries_one ℤ] at h
  calc PowerSeries.ramanujanPsi ℤ
      = (fSeries 1 ℤ * PowerSeries.ramanujanPsi ℤ) * invFSeries 1 ℤ := by
        rw [mul_comm (fSeries 1 ℤ), mul_assoc, fSeries_mul_invFSeries, mul_one]
    _ = fSeries 2 ℤ ^ 2 * invFSeries 1 ℤ := by rw [h]

private lemma expand_three_ramanujanPsi_eq_fSeries_int :
    PowerSeries.expand 3 (NeZero.ne 3) (PowerSeries.ramanujanPsi ℤ) =
      fSeries 6 ℤ ^ 2 * invFSeries 3 ℤ := by
  rw [ramanujanPsi_eq_fSeries_int, map_mul, map_pow, expand_fSeries, expand_invFSeries]

private lemma rescale_neg_one_ramanujanPhi_eq_fSeries_int :
    PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ) =
      fSeries 1 ℤ ^ 2 * invFSeries 2 ℤ := by
  have hphi := PowerSeries.ramanujanPhi_mul_pentagonalSeries_sq_mul_expand_four_sq (R := ℤ)
  rw [← fSeries_def 2, ← fSeries_def 4, ← fSeries_one ℤ] at hphi
  have hres := congrArg (PowerSeries.rescale (-1 : ℤ)) hphi
  have hres2 : PowerSeries.rescale (-1 : ℤ) (fSeries 2 ℤ) = fSeries 2 ℤ := by
    ext n
    rw [coeff_rescale]
    by_cases h2 : 2 ∣ n
    · obtain ⟨k, rfl⟩ := h2
      simp [pow_mul]
    · simp [fSeries_def, coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2]
  have hres4 : PowerSeries.rescale (-1 : ℤ) (fSeries 4 ℤ) = fSeries 4 ℤ := by
    ext n
    rw [coeff_rescale]
    by_cases h4 : 4 ∣ n
    · obtain ⟨k, rfl⟩ := h4
      have : (-1 : ℤ) ^ (4 * k) = 1 := by
        rw [show 4 * k = 2 * (2 * k) by omega, pow_mul]
        norm_num
      simp [this]
    · simp [fSeries_def, coeff_expand_of_not_dvd 4 (NeZero.ne 4) _ h4]
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, rescale_neg_one_fSeries ℤ,
    hres2, hres4] at hres
  have hunit : PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ) * fSeries 2 ℤ ^ 6 =
      fSeries 1 ℤ ^ 2 * fSeries 2 ℤ ^ 5 := by
    calc PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ) * fSeries 2 ℤ ^ 6
        = (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ) *
            (fSeries 2 ℤ ^ 3 * invFSeries 1 ℤ * invFSeries 4 ℤ) ^ 2 * fSeries 4 ℤ ^ 2) *
            (fSeries 1 ℤ * fSeries 1 ℤ) := by
          have hi1 : invFSeries 1 ℤ * fSeries 1 ℤ = 1 := invFSeries_mul_fSeries 1 ℤ
          have hi4 : invFSeries 4 ℤ * fSeries 4 ℤ = 1 := invFSeries_mul_fSeries 4 ℤ
          calc PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ) * fSeries 2 ℤ ^ 6
              = PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ) * fSeries 2 ℤ ^ 6 *
                  (invFSeries 1 ℤ * fSeries 1 ℤ) ^ 2 * (invFSeries 4 ℤ * fSeries 4 ℤ) ^ 2 := by
                rw [hi1, hi4]; ring
            _ = _ := by ring
      _ = fSeries 1 ℤ ^ 2 * fSeries 2 ℤ ^ 5 := by rw [hres]; ring
  calc PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)
      = (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ) * fSeries 2 ℤ ^ 6) *
          invFSeries 2 ℤ ^ 6 := by
        have hi2 : fSeries 2 ℤ * invFSeries 2 ℤ = 1 := fSeries_mul_invFSeries 2 ℤ
        calc PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)
            = PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ) *
                (fSeries 2 ℤ * invFSeries 2 ℤ) ^ 6 := by rw [hi2]; ring
          _ = _ := by ring
    _ = fSeries 1 ℤ ^ 2 * invFSeries 2 ℤ := by
        rw [hunit]
        have hi2 : fSeries 2 ℤ * invFSeries 2 ℤ = 1 := fSeries_mul_invFSeries 2 ℤ
        calc fSeries 1 ℤ ^ 2 * fSeries 2 ℤ ^ 5 * invFSeries 2 ℤ ^ 6
            = fSeries 1 ℤ ^ 2 * (fSeries 2 ℤ * invFSeries 2 ℤ) ^ 5 * invFSeries 2 ℤ := by ring
          _ = fSeries 1 ℤ ^ 2 * invFSeries 2 ℤ := by rw [hi2]; ring

private lemma expand_two_rescale_neg_one_ramanujanPhi_eq_fSeries_int :
    PowerSeries.expand 2 (NeZero.ne 2)
      (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) =
      fSeries 2 ℤ ^ 2 * invFSeries 4 ℤ := by
  rw [rescale_neg_one_ramanujanPhi_eq_fSeries_int, map_mul, map_pow, expand_fSeries,
    expand_invFSeries]

private lemma expand_six_rescale_neg_one_ramanujanPhi_eq_fSeries_int :
    PowerSeries.expand 6 (NeZero.ne 6)
      (PowerSeries.rescale (-1 : ℤ) (PowerSeries.ramanujanPhi ℤ)) =
      fSeries 6 ℤ ^ 2 * invFSeries 12 ℤ := by
  rw [rescale_neg_one_ramanujanPhi_eq_fSeries_int, map_mul, map_pow, expand_fSeries,
    expand_invFSeries]

private lemma rescale_neg_one_fSeries_even_int (k : ℕ) [NeZero k] :
    PowerSeries.rescale (-1 : ℤ) (@fSeries (2 * k) ⟨mul_ne_zero (NeZero.ne 2) (NeZero.ne k)⟩ ℤ _) =
      @fSeries (2 * k) ⟨mul_ne_zero (NeZero.ne 2) (NeZero.ne k)⟩ ℤ _ := by
  ext n
  rw [coeff_rescale]
  by_cases h2 : 2 * k ∣ n
  · obtain ⟨m, rfl⟩ := h2
    have : (-1 : ℤ) ^ (2 * k * m) = 1 := by
      rw [mul_assoc, pow_mul]
      norm_num
    simp [this]
  · simp [fSeries_def, coeff_expand_of_not_dvd (2 * k) _ _ h2]

private lemma rescale_neg_one_invFSeries_even_int (k : ℕ) [NeZero k] :
    PowerSeries.rescale (-1 : ℤ)
        (@invFSeries (2 * k) ⟨mul_ne_zero (NeZero.ne 2) (NeZero.ne k)⟩ ℤ _) =
      @invFSeries (2 * k) ⟨mul_ne_zero (NeZero.ne 2) (NeZero.ne k)⟩ ℤ _ := by
  have hi : @fSeries (2 * k) ⟨mul_ne_zero (NeZero.ne 2) (NeZero.ne k)⟩ ℤ _ *
      @invFSeries (2 * k) ⟨mul_ne_zero (NeZero.ne 2) (NeZero.ne k)⟩ ℤ _ = 1 :=
    fSeries_mul_invFSeries _ ℤ
  have hres := congrArg (PowerSeries.rescale (-1 : ℤ)) hi
  rw [map_mul, map_one, rescale_neg_one_fSeries_even_int k] at hres
  exact (invFSeries_eq_of_mul_eq_one hres).symm

private lemma fSeries_one_cube_mul_invFSeries_three_int :
    fSeries 1 ℤ ^ 3 * invFSeries 3 ℤ =
      fSeries 4 ℤ ^ 3 * invFSeries 12 ℤ -
        3 * PowerSeries.X * fSeries 2 ℤ ^ 2 * fSeries 12 ℤ ^ 3 *
          invFSeries 4 ℤ * invFSeries 6 ℤ ^ 2 := by
  have h := fSeries_one_cube_mul_psi_three_int
  rw [expand_three_ramanujanPsi_eq_fSeries_int,
    expand_six_rescale_neg_one_ramanujanPhi_eq_fSeries_int,
    expand_two_rescale_neg_one_ramanujanPhi_eq_fSeries_int] at h
  have hi6 : fSeries 6 ℤ * invFSeries 6 ℤ = 1 := fSeries_mul_invFSeries 6 ℤ
  calc fSeries 1 ℤ ^ 3 * invFSeries 3 ℤ
      = (fSeries 1 ℤ ^ 3 * (fSeries 6 ℤ ^ 2 * invFSeries 3 ℤ)) * invFSeries 6 ℤ ^ 2 := by
        calc fSeries 1 ℤ ^ 3 * invFSeries 3 ℤ
            = fSeries 1 ℤ ^ 3 * invFSeries 3 ℤ * (fSeries 6 ℤ * invFSeries 6 ℤ) ^ 2 := by
              rw [hi6]; ring
          _ = _ := by ring
    _ = (fSeries 4 ℤ ^ 3 * (fSeries 6 ℤ ^ 2 * invFSeries 12 ℤ) -
          3 * PowerSeries.X * (fSeries 2 ℤ ^ 2 * invFSeries 4 ℤ) * fSeries 12 ℤ ^ 3) *
          invFSeries 6 ℤ ^ 2 := by rw [h]
    _ = fSeries 4 ℤ ^ 3 * invFSeries 12 ℤ * (fSeries 6 ℤ * invFSeries 6 ℤ) ^ 2 -
          3 * PowerSeries.X * fSeries 2 ℤ ^ 2 * fSeries 12 ℤ ^ 3 *
            invFSeries 4 ℤ * invFSeries 6 ℤ ^ 2 := by ring
    _ = fSeries 4 ℤ ^ 3 * invFSeries 12 ℤ -
          3 * PowerSeries.X * fSeries 2 ℤ ^ 2 * fSeries 12 ℤ ^ 3 *
            invFSeries 4 ℤ * invFSeries 6 ℤ ^ 2 := by rw [hi6]; ring

private lemma fSeries_one_mul_invFSeries_three_cube_int :
    fSeries 1 ℤ * invFSeries 3 ℤ ^ 3 =
      fSeries 2 ℤ * fSeries 4 ℤ ^ 2 * fSeries 12 ℤ ^ 2 * invFSeries 6 ℤ ^ 7 -
        PowerSeries.X * fSeries 2 ℤ ^ 3 * fSeries 12 ℤ ^ 6 *
          invFSeries 4 ℤ ^ 2 * invFSeries 6 ℤ ^ 9 := by
  have h := psi_one_mul_fSeries_three_cube_int
  rw [ramanujanPsi_eq_fSeries_int, expand_six_rescale_neg_one_ramanujanPhi_eq_fSeries_int,
    expand_two_rescale_neg_one_ramanujanPhi_eq_fSeries_int] at h
  have hi2 : fSeries 2 ℤ * invFSeries 2 ℤ = 1 := fSeries_mul_invFSeries 2 ℤ
  have hplus : invFSeries 1 ℤ * fSeries 3 ℤ ^ 3 =
      fSeries 4 ℤ ^ 3 * fSeries 6 ℤ ^ 2 * invFSeries 2 ℤ ^ 2 * invFSeries 12 ℤ +
        PowerSeries.X * fSeries 12 ℤ ^ 3 * invFSeries 4 ℤ := by
    calc invFSeries 1 ℤ * fSeries 3 ℤ ^ 3
        = ((fSeries 2 ℤ ^ 2 * invFSeries 1 ℤ) * fSeries 3 ℤ ^ 3) * invFSeries 2 ℤ ^ 2 := by
          calc invFSeries 1 ℤ * fSeries 3 ℤ ^ 3
              = invFSeries 1 ℤ * fSeries 3 ℤ ^ 3 * (fSeries 2 ℤ * invFSeries 2 ℤ) ^ 2 := by
                rw [hi2]; ring
            _ = _ := by ring
      _ = (fSeries 4 ℤ ^ 3 * (fSeries 6 ℤ ^ 2 * invFSeries 12 ℤ) +
            PowerSeries.X * (fSeries 2 ℤ ^ 2 * invFSeries 4 ℤ) * fSeries 12 ℤ ^ 3) *
            invFSeries 2 ℤ ^ 2 := by rw [h]
      _ = fSeries 4 ℤ ^ 3 * fSeries 6 ℤ ^ 2 * invFSeries 2 ℤ ^ 2 * invFSeries 12 ℤ +
            PowerSeries.X * fSeries 12 ℤ ^ 3 * invFSeries 4 ℤ *
              (fSeries 2 ℤ * invFSeries 2 ℤ) ^ 2 := by ring
      _ = fSeries 4 ℤ ^ 3 * fSeries 6 ℤ ^ 2 * invFSeries 2 ℤ ^ 2 * invFSeries 12 ℤ +
            PowerSeries.X * fSeries 12 ℤ ^ 3 * invFSeries 4 ℤ := by rw [hi2]; ring
  have hres1_inv : PowerSeries.rescale (-1 : ℤ) (invFSeries 1 ℤ) =
      fSeries 1 ℤ * fSeries 4 ℤ * invFSeries 2 ℤ ^ 3 := by
    have h1 := congrArg (PowerSeries.rescale (-1 : ℤ)) (fSeries_mul_invFSeries 1 ℤ)
    rw [map_mul, map_one, rescale_neg_one_fSeries ℤ] at h1
    have hi1 : fSeries 1 ℤ * invFSeries 1 ℤ = 1 := fSeries_mul_invFSeries 1 ℤ
    have hi4 : fSeries 4 ℤ * invFSeries 4 ℤ = 1 := fSeries_mul_invFSeries 4 ℤ
    calc PowerSeries.rescale (-1 : ℤ) (invFSeries 1 ℤ)
        = (fSeries 1 ℤ * fSeries 4 ℤ * invFSeries 2 ℤ ^ 3) *
            ((fSeries 2 ℤ ^ 3 * invFSeries 1 ℤ * invFSeries 4 ℤ) *
              PowerSeries.rescale (-1 : ℤ) (invFSeries 1 ℤ)) := by
          calc PowerSeries.rescale (-1 : ℤ) (invFSeries 1 ℤ)
              = PowerSeries.rescale (-1 : ℤ) (invFSeries 1 ℤ) *
                  (fSeries 1 ℤ * invFSeries 1 ℤ) * (fSeries 4 ℤ * invFSeries 4 ℤ) *
                  (fSeries 2 ℤ * invFSeries 2 ℤ) ^ 3 := by rw [hi1, hi4, hi2]; ring
            _ = _ := by ring
      _ = fSeries 1 ℤ * fSeries 4 ℤ * invFSeries 2 ℤ ^ 3 := by rw [h1, mul_one]
  have hres3 : PowerSeries.rescale (-1 : ℤ) (fSeries 3 ℤ) =
      fSeries 6 ℤ ^ 3 * invFSeries 3 ℤ * invFSeries 12 ℤ := by
    have h3 := congrArg (PowerSeries.expand 3 (NeZero.ne 3)) (rescale_neg_one_fSeries ℤ)
    have hexp_res : PowerSeries.expand 3 (NeZero.ne 3)
        (PowerSeries.rescale (-1 : ℤ) (fSeries 1 ℤ)) =
        PowerSeries.rescale (-1 : ℤ) (fSeries 3 ℤ) := by
      ext m
      rw [coeff_rescale]
      by_cases h3m : 3 ∣ m
      · obtain ⟨r, rfl⟩ := h3m
        nth_rw 1 [coeff_expand_mul]
        rw [coeff_rescale]
        have : (-1 : ℤ) ^ (3 * r) = (-1 : ℤ) ^ r := by
          rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · rw [(show Even (3 * (k + k)) from ⟨3 * k, by ring⟩).neg_one_pow,
              (show Even (k + k) from ⟨k, rfl⟩).neg_one_pow]
          · rw [(show Odd (3 * (2 * k + 1)) from ⟨3 * k + 1, by ring⟩).neg_one_pow,
              (show Odd (2 * k + 1) from ⟨k, rfl⟩).neg_one_pow]
        rw [this, fSeries_def 3, coeff_expand_mul, fSeries_one]
      · rw [coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ h3m,
          fSeries_def, coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ h3m, mul_zero]
    rw [hexp_res, map_mul, map_mul, map_pow, expand_fSeries, expand_invFSeries, expand_invFSeries]
      at h3
    exact h3
  have hminus := congrArg (PowerSeries.rescale (-1 : ℤ)) hplus
  have hres2 : PowerSeries.rescale (-1 : ℤ) (fSeries 2 ℤ) = fSeries 2 ℤ :=
    rescale_neg_one_fSeries_even_int 1
  have hres4 : PowerSeries.rescale (-1 : ℤ) (fSeries 4 ℤ) = fSeries 4 ℤ :=
    rescale_neg_one_fSeries_even_int 2
  have hres6 : PowerSeries.rescale (-1 : ℤ) (fSeries 6 ℤ) = fSeries 6 ℤ :=
    rescale_neg_one_fSeries_even_int 3
  have hres12 : PowerSeries.rescale (-1 : ℤ) (fSeries 12 ℤ) = fSeries 12 ℤ :=
    rescale_neg_one_fSeries_even_int 6
  have hres2i : PowerSeries.rescale (-1 : ℤ) (invFSeries 2 ℤ) = invFSeries 2 ℤ :=
    rescale_neg_one_invFSeries_even_int 1
  have hres4i : PowerSeries.rescale (-1 : ℤ) (invFSeries 4 ℤ) = invFSeries 4 ℤ :=
    rescale_neg_one_invFSeries_even_int 2
  have hres12i : PowerSeries.rescale (-1 : ℤ) (invFSeries 12 ℤ) = invFSeries 12 ℤ :=
    rescale_neg_one_invFSeries_even_int 6
  rw [map_mul, map_pow, map_add, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
    map_mul, map_mul, map_pow, rescale_X, map_neg, map_one, neg_one_mul,
    hres1_inv, hres3, hres4, hres6, hres2i, hres12i, hres12, hres4i] at hminus
  set E0 := fSeries 4 ℤ ^ 3 * fSeries 6 ℤ ^ 2 * invFSeries 2 ℤ ^ 2 * invFSeries 12 ℤ
  set O0 := PowerSeries.X * fSeries 12 ℤ ^ 3 * invFSeries 4 ℤ
  have hdiff : E0 ^ 2 - O0 ^ 2 =
      fSeries 4 ℤ * fSeries 6 ℤ ^ 9 * invFSeries 2 ℤ ^ 3 * invFSeries 12 ℤ ^ 3 := by
    have hprod : (E0 + O0) * (E0 - O0) =
        (invFSeries 1 ℤ * fSeries 3 ℤ ^ 3) *
          ((fSeries 1 ℤ * fSeries 4 ℤ * invFSeries 2 ℤ ^ 3) *
            (fSeries 6 ℤ ^ 3 * invFSeries 3 ℤ * invFSeries 12 ℤ) ^ 3) := by
      rw [← hplus, sub_eq_add_neg, show -O0 = -PowerSeries.X * fSeries 12 ℤ ^ 3 * invFSeries 4 ℤ by
        dsimp only [O0]; ring, ← hminus]
    have hi1 : invFSeries 1 ℤ * fSeries 1 ℤ = 1 := invFSeries_mul_fSeries 1 ℤ
    have hi3 : fSeries 3 ℤ * invFSeries 3 ℤ = 1 := fSeries_mul_invFSeries 3 ℤ
    calc E0 ^ 2 - O0 ^ 2
        = (E0 + O0) * (E0 - O0) := by ring
      _ = (invFSeries 1 ℤ * fSeries 1 ℤ) * (fSeries 3 ℤ * invFSeries 3 ℤ) ^ 3 *
            fSeries 4 ℤ * fSeries 6 ℤ ^ 9 * invFSeries 2 ℤ ^ 3 * invFSeries 12 ℤ ^ 3 := by
          rw [hprod]; ring
      _ = fSeries 4 ℤ * fSeries 6 ℤ ^ 9 * invFSeries 2 ℤ ^ 3 * invFSeries 12 ℤ ^ 3 := by
          rw [hi1, hi3]; ring
  have htarget : (fSeries 1 ℤ * invFSeries 3 ℤ ^ 3) * (E0 + O0) = 1 := by
    rw [← hplus]
    have hi1 : fSeries 1 ℤ * invFSeries 1 ℤ = 1 := fSeries_mul_invFSeries 1 ℤ
    have hi3 : invFSeries 3 ℤ * fSeries 3 ℤ = 1 := invFSeries_mul_fSeries 3 ℤ
    calc (fSeries 1 ℤ * invFSeries 3 ℤ ^ 3) * (invFSeries 1 ℤ * fSeries 3 ℤ ^ 3)
        = (fSeries 1 ℤ * invFSeries 1 ℤ) * (invFSeries 3 ℤ * fSeries 3 ℤ) ^ 3 := by ring
      _ = 1 := by rw [hi1, hi3]; ring
  have hi4 : fSeries 4 ℤ * invFSeries 4 ℤ = 1 := fSeries_mul_invFSeries 4 ℤ
  have hi6 : fSeries 6 ℤ * invFSeries 6 ℤ = 1 := fSeries_mul_invFSeries 6 ℤ
  have hi12 : fSeries 12 ℤ * invFSeries 12 ℤ = 1 := fSeries_mul_invFSeries 12 ℤ
  calc fSeries 1 ℤ * invFSeries 3 ℤ ^ 3
      = (fSeries 1 ℤ * invFSeries 3 ℤ ^ 3) *
          ((fSeries 4 ℤ * fSeries 6 ℤ ^ 9 * invFSeries 2 ℤ ^ 3 * invFSeries 12 ℤ ^ 3) *
            (fSeries 2 ℤ ^ 3 * fSeries 12 ℤ ^ 3 * invFSeries 4 ℤ * invFSeries 6 ℤ ^ 9)) := by
        calc fSeries 1 ℤ * invFSeries 3 ℤ ^ 3
            = (fSeries 1 ℤ * invFSeries 3 ℤ ^ 3) *
                (fSeries 4 ℤ * invFSeries 4 ℤ) * (fSeries 6 ℤ * invFSeries 6 ℤ) ^ 9 *
                (invFSeries 2 ℤ * fSeries 2 ℤ) ^ 3 * (fSeries 12 ℤ * invFSeries 12 ℤ) ^ 3 := by
              rw [hi4, hi6, invFSeries_mul_fSeries, hi12]; ring
          _ = _ := by ring
    _ = ((fSeries 1 ℤ * invFSeries 3 ℤ ^ 3) * (E0 + O0)) * (E0 - O0) *
          (fSeries 2 ℤ ^ 3 * fSeries 12 ℤ ^ 3 * invFSeries 4 ℤ * invFSeries 6 ℤ ^ 9) := by
        rw [← hdiff]; ring
    _ = (E0 - O0) *
          (fSeries 2 ℤ ^ 3 * fSeries 12 ℤ ^ 3 * invFSeries 4 ℤ * invFSeries 6 ℤ ^ 9) := by
        rw [htarget, one_mul]
    _ = fSeries 2 ℤ * fSeries 4 ℤ ^ 2 * fSeries 12 ℤ ^ 2 * invFSeries 6 ℤ ^ 7 *
          (fSeries 2 ℤ * invFSeries 2 ℤ) ^ 2 * (fSeries 4 ℤ * invFSeries 4 ℤ) *
          (fSeries 6 ℤ * invFSeries 6 ℤ) ^ 2 * (fSeries 12 ℤ * invFSeries 12 ℤ) -
          PowerSeries.X * fSeries 2 ℤ ^ 3 * fSeries 12 ℤ ^ 6 *
            invFSeries 4 ℤ ^ 2 * invFSeries 6 ℤ ^ 9 := by
        dsimp only [E0, O0]; ring
    _ = fSeries 2 ℤ * fSeries 4 ℤ ^ 2 * fSeries 12 ℤ ^ 2 * invFSeries 6 ℤ ^ 7 -
          PowerSeries.X * fSeries 2 ℤ ^ 3 * fSeries 12 ℤ ^ 6 *
            invFSeries 4 ℤ ^ 2 * invFSeries 6 ℤ ^ 9 := by
        rw [hi2, hi4, hi6, hi12]; ring

/-! ### Main 2-Dissection Theorems over Arbitrary Commutative Rings -/

/-- **2-dissection of $f_1 / f_3^3$**: over any commutative ring `R`,
$f_1 f_3^{-3} = f_2 f_4^2 f_{12}^2 f_6^{-7} - X f_2^3 f_{12}^6 f_4^{-2} f_6^{-9}$. -/
theorem fSeries_one_mul_invFSeries_three_cube (R : Type*) [CommRing R] :
    fSeries 1 R * invFSeries 3 R ^ 3 =
      fSeries 2 R * fSeries 4 R ^ 2 * fSeries 12 R ^ 2 * invFSeries 6 R ^ 7 -
        PowerSeries.X * fSeries 2 R ^ 3 * fSeries 12 R ^ 6 *
          invFSeries 4 R ^ 2 * invFSeries 6 R ^ 9 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) fSeries_one_mul_invFSeries_three_cube_int
  simpa only [map_mul, map_sub, map_pow, map_fSeries, map_invFSeries, map_X] using h

/-- **2-dissection of $f_1^3 / f_3$**: over any commutative ring `R`,
$f_1^3 f_3^{-1} = f_4^3 f_{12}^{-1} - 3 X f_2^2 f_{12}^3 f_4^{-1} f_6^{-2}$. -/
theorem fSeries_one_cube_mul_invFSeries_three (R : Type*) [CommRing R] :
    fSeries 1 R ^ 3 * invFSeries 3 R =
      fSeries 4 R ^ 3 * invFSeries 12 R -
        3 * PowerSeries.X * fSeries 2 R ^ 2 * fSeries 12 R ^ 3 *
          invFSeries 4 R * invFSeries 6 R ^ 2 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) fSeries_one_cube_mul_invFSeries_three_int
  simpa only [map_mul, map_sub, map_pow, map_ofNat, map_fSeries, map_invFSeries, map_X] using h

end Papers.arxiv_2508_03927
