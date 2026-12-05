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

public import PaperLib.NumberTheory.QSeries.Lebesgue
public import PaperLib.NumberTheory.QSeries.TwoDissection
public import Mathlib.Algebra.Polynomial.Laurent

/-!
# Formal Quintuple Product Identity and Generalized Power-Series Foundations

This module establishes the foundational formal power series machinery for `arXiv:2505.19991v1`
("From crank to congruences" by T. Amdeberhan and M. Merca), proved with standard Lean axioms:

1. General helper bridges for power-series expansion composition, inverse-of-unit functoriality,
   and right-handed formal Jacobi triple product convergence.
2. **General Formal Quintuple Product Identity** (`tprod_quintuple_product`) over any commutative
   ring `R` with `[TopologicalSpace R] [T2Space R]` and `constantCoeff u = 0 ∨ constantCoeff d = 0`.
3. **Single-base $q$-Pochhammer product factorization** (`tprod_quintuple_mul_eq`).
4. **Unscaled Bivariate Formal Quintuple Product Identity** (`laurent_quintuple_product`) in
   `(LaurentPolynomial ℤ)⟦X⟧`.

## Main declarations

* `Papers.«arxiv-2505.19991».summable_quintuple_branch_left`,
  `Papers.«arxiv-2505.19991».summable_quintuple_branch_right`.
* `Papers.«arxiv-2505.19991».tprod_quintuple_product`,
  `Papers.«arxiv-2505.19991».tprod_quintuple_mul_eq`,
  `Papers.«arxiv-2505.19991».laurent_quintuple_product`.

## Source correspondence

* Section 1 and Section 4 / 7.4 of `main.tex`: formal bivariate quintuple product foundation for
  Ramanujan's $5$-dissection, Fine's identity, and Cooper's identity.
-/

@[expose] public section

namespace Papers.arxiv_2505_19991

open QAnalogue
open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Section 1: Generalized Formal Jacobi Triple Product and Discrete Cauchy Products -/

section FormalFoundations

private lemma two_mul_tri_nat (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma two_mul_tri_pred_nat (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases n with _ | m
  · rfl
  · rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]; exact two_mul_tri_nat m

lemma coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {f g : R⟦X⟧} {n : ℕ}
    (h : PowerSeries.X ^ (n + 1) ∣ f - g) :
    PowerSeries.coeff n f = PowerSeries.coeff n g := by
  have h0 := PowerSeries.X_pow_dvd_iff.mp h n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at h0

lemma expand_expand_eq {R : Type*} [CommRing R] {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (f : R⟦X⟧) :
    PowerSeries.expand p hp (PowerSeries.expand q hq f) =
      PowerSeries.expand (p * q) (mul_ne_zero hp hq) f := by
  ext n; by_cases h : p * q ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [PowerSeries.coeff_expand_mul, mul_assoc, PowerSeries.coeff_expand_mul,
      PowerSeries.coeff_expand_mul]
  · rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ h]; by_cases hp' : p ∣ n
    · obtain ⟨r, rfl⟩ := hp'; rw [PowerSeries.coeff_expand_mul]
      exact PowerSeries.coeff_expand_of_not_dvd q hq f fun ⟨k, hk⟩ ↦ h ⟨k, by rw [hk, mul_assoc]⟩
    · exact PowerSeries.coeff_expand_of_not_dvd p hp _ hp'

lemma map_invOfUnit_one {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {u : R⟦X⟧}
    (hu : PowerSeries.constantCoeff u = 1) :
    PowerSeries.map φ (PowerSeries.invOfUnit u 1) =
      PowerSeries.invOfUnit (PowerSeries.map φ u) 1 := by
  have hcc : PowerSeries.constantCoeff (PowerSeries.map φ u) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hu, map_one]
  refine (PowerSeries.isUnit_iff_constantCoeff.mpr (hcc ▸ isUnit_one)).mul_left_cancel ?_
  rw [← map_mul, PowerSeries.mul_invOfUnit u 1 hu, map_one, PowerSeries.mul_invOfUnit _ 1 hcc]

private lemma dvd_unit_mul_qPochhammer_mul_qBinom_sub_one {R : Type*} [CommRing R] (q : R)
    {M N j : ℕ} (hMN : M ≤ N) (hMj : M ≤ j) (hMj' : M ≤ 2 * N - j) (hj : j ≤ 2 * N) :
    q ^ (M + 1) ∣ (qPochhammer q q j * qPochhammer q q (2 * N - j)) *
      (qPochhammer q q N * qBinom q (2 * N) j - 1) := by
  have dvd_sub_one : ∀ (a : R) (d : ℕ), a ∣ qPochhammer a q d - 1 := fun a d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [qPochhammer_succ_right, show qPochhammer a q d * (1 - a * q ^ d) - 1 =
        (qPochhammer a q d - 1) - a * (qPochhammer a q d * q ^ d) by ring]
      exact dvd_sub ih (dvd_mul_right a _)
  have dvd_self : ∀ {m : ℕ}, M ≤ m → q ^ (M + 1) ∣ qPochhammer q q m - qPochhammer q q M :=
    fun hMm ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMm
      rw [qPochhammer_add, ← mul_sub_one, ← pow_succ']
      exact dvd_mul_of_dvd_right (dvd_sub_one (q ^ (M + 1)) d) _
  have hmul : (qPochhammer q q j * qPochhammer q q (2 * N - j)) *
        (qPochhammer q q N * qBinom q (2 * N) j - 1) =
      qPochhammer q q N * qPochhammer q q (2 * N) -
        qPochhammer q q j * qPochhammer q q (2 * N - j) := by
    rw [mul_sub, mul_one]; congr 1; rw [← qBinom_mul_qPochhammer_mul_qPochhammer q hj]; ring
  rw [hmul]; set P := qPochhammer q q M
  rw [show qPochhammer q q N * qPochhammer q q (2 * N) -
      qPochhammer q q j * qPochhammer q q (2 * N - j) =
      (qPochhammer q q N - P) * qPochhammer q q (2 * N) + P * (qPochhammer q q (2 * N) - P) -
      (qPochhammer q q j - P) * qPochhammer q q (2 * N - j) -
      P * (qPochhammer q q (2 * N - j) - P) by ring]
  exact dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_left (dvd_self hMN) _)
    (dvd_mul_of_dvd_right (dvd_self (by omega : M ≤ 2 * N)) _))
    (dvd_mul_of_dvd_left (dvd_self hMj) _)) (dvd_mul_of_dvd_right (dvd_self hMj') _)

private lemma X_pow_dvd_jacobiTerm_of_right {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (hb : PowerSeries.constantCoeff b = 0) {n : ℕ} {k : ℤ}
    (hk : k ∉ Finset.Icc (-(n : ℤ)) (n + 1)) :
    PowerSeries.X ^ (n + 1) ∣ jacobiTerm a b k := by
  have hXb := PowerSeries.X_dvd_iff.mpr hb
  have htri : ∀ r : ℕ, n + 1 ≤ r → n + 1 ≤ r * (r + 1) / 2 := fun r hr ↦ by
    have := two_mul_tri_nat r; rcases n with _ | _ <;> nlinarith
  cases k with
  | ofNat m =>
    have hm : n + 2 ≤ m := by rw [Int.ofNat_eq_natCast, Finset.mem_Icc] at hk; omega
    have hle : n + 1 ≤ m * (m - 1) / 2 := by
      have h1 := htri (m - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega), Nat.mul_comm] at h1
    rw [Int.ofNat_eq_natCast, jacobiTerm_natCast]
    exact dvd_mul_of_dvd_right
      ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) hle).trans (pow_dvd_pow_of_dvd hXb _)) _
  | negSucc r =>
    have hr : n ≤ r := by rw [Finset.mem_Icc] at hk; omega
    rw [jacobiTerm_negSucc]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow (PowerSeries.X : R⟦X⟧)
      (htri (r + 1) (by omega))).trans (pow_dvd_pow_of_dvd hXb _)) _

private lemma hasSum_jacobiTerm_of_right {R : Type*} [CommRing R] [TopologicalSpace R]
    {a b : R⟦X⟧} (hb : PowerSeries.constantCoeff b = 0) :
    HasSum (jacobiTerm a b) (PowerSeries.mk fun n ↦
      PowerSeries.coeff n (∑ k ∈ Finset.Icc (-(n : ℤ)) (n + 1), jacobiTerm a b k)) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  rw [PowerSeries.coeff_mk, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun k hk ↦
    PowerSeries.X_pow_dvd_iff.mp (X_pow_dvd_jacobiTerm_of_right hb hk) n (Nat.lt_succ_self n)

private lemma jacobi_triple_product_right {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {a b : R⟦X⟧} (hb : PowerSeries.constantCoeff b = 0) :
    (∏' n : ℕ, (1 - (a * b) ^ (n + 1))) * (∏' n : ℕ, (1 + a * (a * b) ^ n)) *
        (∏' n : ℕ, (1 + b * (a * b) ^ n)) = ∑' k : ℤ, jacobiTerm a b k := by
  set q : R⟦X⟧ := a * b
  have hq0 : PowerSeries.constantCoeff q = 0 := by simp [q, hb]
  have hXq := PowerSeries.X_dvd_iff.mpr hq0
  rw [(hasSum_jacobiTerm_of_right (a := a) hb).tsum_eq]; ext n; rw [PowerSeries.coeff_mk]
  set N : ℕ := 2 * n + 2
  have hd_add : ∀ c : R⟦X⟧, PowerSeries.X ^ (n + 1) ∣
      (∏' i : ℕ, (1 + c * q ^ i)) - ∏ i ∈ Finset.range N, (1 + c * q ^ i) := fun c ↦ by
    rw [PowerSeries.X_pow_dvd_iff]; intro k hk
    rw [map_sub, (PowerSeries.hasProd_one_add_mul_pow c hq0).tprod_eq,
      PowerSeries.coeff_mk, sub_eq_zero]
    refine (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (by omega : k + 1 ≤ N)) fun i hi ↦ ?_).symm
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi; rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega : k + 1 ≤ i)).trans
      (pow_dvd_pow_of_dvd hXq i)) c
  have hd0 : PowerSeries.X ^ (n + 1) ∣
      (∏' i : ℕ, (1 - q ^ (i + 1))) - ∏ i ∈ Finset.range N, (1 - q ^ (i + 1)) := by
    rw [PowerSeries.X_pow_dvd_iff]; intro k hk
    rw [map_sub, (PowerSeries.hasProd_one_sub_pow_succ hq0).tprod_eq,
      PowerSeries.coeff_mk, sub_eq_zero]
    refine (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (by omega : k ≤ N)) fun i hi ↦ ?_).symm
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi; rw [sub_sub_cancel_left]
    exact dvd_neg.mpr ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega : k + 1 ≤ i + 1)).trans
      (pow_dvd_pow_of_dvd hXq (i + 1)))
  set P0 := ∏' i : ℕ, (1 - q ^ (i + 1)); set P1 := ∏' i : ℕ, (1 + a * q ^ i)
  set P2 := ∏' i : ℕ, (1 + b * q ^ i); set Q0 := ∏ i ∈ Finset.range N, (1 - q ^ (i + 1))
  set Q1 := ∏ i ∈ Finset.range N, (1 + a * q ^ i); set Q2 := ∏ i ∈ Finset.range N, (1 + b * q ^ i)
  have hd_prod : PowerSeries.X ^ (n + 1) ∣ P0 * P1 * P2 - Q0 * Q1 * Q2 := by
    rw [show P0 * P1 * P2 - Q0 * Q1 * Q2 =
      (P0 - Q0) * (P1 * P2) + Q0 * ((P1 - Q1) * P2 + Q1 * (P2 - Q2)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hd0 _) (dvd_mul_of_dvd_right
      (dvd_add (dvd_mul_of_dvd_left (hd_add a) _) (dvd_mul_of_dvd_right (hd_add b) _)) _)
  rw [coeff_eq_of_X_pow_dvd_sub hd_prod]
  have hdvd_fin : PowerSeries.X ^ (n + 1) ∣ Q0 * Q1 * Q2 -
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, jacobiTerm a b k := by
    have hprod_eq : Q0 * Q1 * Q2 = ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (qPochhammer q q N * qBinom q (2 * N) (N + k).toNat) * jacobiTerm a b k := by
      dsimp only [Q0, Q1, Q2]
      rw [mul_assoc, ← Finset.prod_mul_distrib, ← qPochhammer_self_eq_prod_range,
        prod_one_add_mul_one_add_eq_sum_Icc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hprod_eq, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ ↦ ?_; rw [← sub_one_mul]
    by_cases hkn : k ∈ Finset.Icc (-(n : ℤ)) (n + 1)
    · set j : ℕ := (N + k).toNat
      have hk' := Finset.mem_Icc.mp hkn
      have hdvd_X := (pow_dvd_pow_of_dvd hXq (n + 1)).trans
        (dvd_unit_mul_qPochhammer_mul_qBinom_sub_one q (by omega : n ≤ N)
          (by omega : n ≤ j) (by omega : n ≤ 2 * N - j) (by omega : j ≤ 2 * N))
      have hcc : ∀ m : ℕ, PowerSeries.constantCoeff (qPochhammer q q m) = 1 := fun m ↦ by
        rw [qPochhammer_def, map_prod]; exact Finset.prod_eq_one fun i _ ↦ by simp [hq0]
      obtain ⟨u, hu⟩ : IsUnit (qPochhammer q q j * qPochhammer q q (2 * N - j)) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, hcc, hcc, mul_one]; exact isUnit_one
      rw [← hu] at hdvd_X
      exact dvd_mul_of_dvd_left (by
        simpa only [← mul_assoc, Units.inv_mul, one_mul] using
          dvd_mul_of_dvd_right hdvd_X (u⁻¹ : (R⟦X⟧)ˣ).val) _
    · exact dvd_mul_of_dvd_right (X_pow_dvd_jacobiTerm_of_right hb hkn) _
  rw [coeff_eq_of_X_pow_dvd_sub hdvd_fin, map_sum, map_sum]
  exact (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k _ hk ↦
    PowerSeries.X_pow_dvd_iff.mp (X_pow_dvd_jacobiTerm_of_right hb hk) n (Nat.lt_succ_self n)).symm

private lemma hasSum_of_X_pow_dvd_compl {R ι : Type*} [CommRing R] [TopologicalSpace R]
    {f : ι → R⟦X⟧} (hf : ∀ d : ℕ, ∃ s : Finset ι, ∀ i, i ∉ s → PowerSeries.X ^ (d + 1) ∣ f i) :
    HasSum f (PowerSeries.mk fun d ↦ PowerSeries.coeff d (∑ i ∈ (hf d).choose, f i)) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  rw [PowerSeries.coeff_mk, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun i hi ↦
    PowerSeries.X_pow_dvd_iff.mp ((hf d).choose_spec i hi) d (Nat.lt_succ_self d)

private lemma coeff_eq_sum_of_hasSum_X_pow_dvd {R ι : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {f : ι → R⟦X⟧} {S : R⟦X⟧} (hS : HasSum f S) {d : ℕ} {s : Finset ι}
    (hs : ∀ i, i ∉ s → PowerSeries.X ^ (d + 1) ∣ f i) :
    PowerSeries.X ^ (d + 1) ∣ S - ∑ i ∈ s, f i := by
  rw [PowerSeries.X_pow_dvd_iff]; intro e he; rw [map_sub, sub_eq_zero, map_sum]
  exact ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff R).mp hS e).unique
    (hasSum_sum_of_ne_finset_zero fun i hi ↦ PowerSeries.X_pow_dvd_iff.mp (hs i hi) e he)

private lemma hasSum_mul_of_X_pow_dvd {R ι₁ ι₂ : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {f : ι₁ → R⟦X⟧} {g : ι₂ → R⟦X⟧} {A B : R⟦X⟧} (hA : HasSum f A) (hB : HasSum g B)
    (hf : ∀ d : ℕ, ∃ s₁ : Finset ι₁, ∀ i, i ∉ s₁ → PowerSeries.X ^ (d + 1) ∣ f i)
    (hg : ∀ d : ℕ, ∃ s₂ : Finset ι₂, ∀ j, j ∉ s₂ → PowerSeries.X ^ (d + 1) ∣ g j) :
    HasSum (fun p : ι₁ × ι₂ ↦ f p.1 * g p.2) (A * B) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  obtain ⟨s₁, hs₁⟩ := hf d; obtain ⟨s₂, hs₂⟩ := hg d
  have hsubA := coeff_eq_sum_of_hasSum_X_pow_dvd hA hs₁
  have hsubB := coeff_eq_sum_of_hasSum_X_pow_dvd hB hs₂
  have hdAB : PowerSeries.X ^ (d + 1) ∣ A * B - (∑ i ∈ s₁, f i) * (∑ j ∈ s₂, g j) := by
    rw [show A * B - (∑ i ∈ s₁, f i) * (∑ j ∈ s₂, g j) =
      (A - ∑ i ∈ s₁, f i) * B + (∑ i ∈ s₁, f i) * (B - ∑ j ∈ s₂, g j) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hsubA _) (dvd_mul_of_dvd_right hsubB _)
  rw [coeff_eq_of_X_pow_dvd_sub hdAB, Finset.sum_mul_sum, ← Finset.sum_product', map_sum]
  refine hasSum_sum_of_ne_finset_zero fun p hp ↦ PowerSeries.X_pow_dvd_iff.mp ?_ d
    (Nat.lt_succ_self d)
  rw [Finset.mem_product, not_and_or] at hp
  exact hp.elim (fun h1 ↦ dvd_mul_of_dvd_left (hs₁ p.1 h1) _)
    (fun h2 ↦ dvd_mul_of_dvd_right (hs₂ p.2 h2) _)

end FormalFoundations

/-! ### Section 2: General Formal Quintuple Product and Bivariate Laurent Identity -/

section FormalQuintupleProduct

private def quintupleSplitEquiv :
    ((ℤ × ℤ) ⊕ (ℤ × ℤ)) ⊕ ((ℤ × ℕ) ⊕ (ℤ × ℕ)) ≃ ℤ × ℤ where
  toFun
    | Sum.inl (Sum.inl (k, j)) => (k + 2 * j, k - j)
    | Sum.inl (Sum.inr (k, j)) => (1 - k - 2 * j, -k + j)
    | Sum.inr (Sum.inl (k, r)) => (k + 2 + 2 * (r : ℤ), k - (r : ℤ))
    | Sum.inr (Sum.inr (k, r)) => (k - 2 * (r : ℤ), k + 1 + (r : ℤ))
  invFun p :=
    let N := p.1 + 2 * p.2
    if N % 3 = 0 then Sum.inl (Sum.inl (N / 3, N / 3 - p.2))
    else if N % 3 = 1 then Sum.inl (Sum.inr (-(N / 3), p.2 - N / 3))
    else if p.2 ≤ N / 3 then Sum.inr (Sum.inl (N / 3, (N / 3 - p.2).toNat))
    else Sum.inr (Sum.inr (N / 3, (p.2 - (N / 3 + 1)).toNat))
  left_inv := by
    rintro ((⟨k, j⟩ | ⟨k, j⟩) | (⟨k, r⟩ | ⟨k, r⟩)) <;> dsimp only
    · have hm : (k + 2 * j + 2 * (k - j)) % 3 = 0 := by omega
      have hd : (k + 2 * j + 2 * (k - j)) / 3 = k := by omega
      simp only [hm, ↓reduceIte, hd]
      exact congrArg (Sum.inl ∘ Sum.inl) (Prod.ext rfl (by omega))
    · have hm : (1 - k - 2 * j + 2 * (-k + j)) % 3 = 1 := by omega
      have hd : (1 - k - 2 * j + 2 * (-k + j)) / 3 = -k := by omega
      simp only [hm, show (1 : ℤ) ≠ 0 by decide, ↓reduceIte, hd]
      exact congrArg (Sum.inl ∘ Sum.inr) (Prod.ext (by omega) (by omega))
    · have hm : (k + 2 + 2 * (r : ℤ) + 2 * (k - (r : ℤ))) % 3 = 2 := by omega
      have hd : (k + 2 + 2 * (r : ℤ) + 2 * (k - (r : ℤ))) / 3 = k := by omega
      have hl : k - (r : ℤ) ≤ k := by omega
      simp only [hm, show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide, ↓reduceIte, hd, hl]
      exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext rfl (by omega))
    · have hm : (k - 2 * (r : ℤ) + 2 * (k + 1 + (r : ℤ))) % 3 = 2 := by omega
      have hd : (k - 2 * (r : ℤ) + 2 * (k + 1 + (r : ℤ))) / 3 = k := by omega
      have hl : ¬ (k + 1 + (r : ℤ) ≤ k) := by omega
      simp only [hm, show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide, ↓reduceIte, hd, hl]
      exact congrArg (Sum.inr ∘ Sum.inr) (Prod.ext rfl (by omega))
  right_inv := fun ⟨n, m⟩ ↦ by
    dsimp only
    rcases (show (n + 2 * m) % 3 = 0 ∨ (n + 2 * m) % 3 = 1 ∨ (n + 2 * m) % 3 = 2 by omega) with
      h0 | h1 | h2
    · simp only [h0, ↓reduceIte]; ext <;> dsimp only <;> omega
    · simp only [h1, show (1 : ℤ) ≠ 0 by decide, ↓reduceIte]; ext <;> dsimp only <;> omega
    · simp only [h2, show (2 : ℤ) ≠ 0 by decide, show (2 : ℤ) ≠ 1 by decide, ↓reduceIte]
      split_ifs with hle <;> (ext <;> dsimp only <;> omega)

lemma three_sq_add_two_nonneg (k : ℤ) : 0 ≤ 3 * k ^ 2 + 2 * k := by
  rcases le_or_gt 0 k with h | h <;> nlinarith

lemma three_sq_sub_four_add_one_nonneg (k : ℤ) : 0 ≤ 3 * k ^ 2 - 4 * k + 1 := by
  rw [show 3 * k ^ 2 - 4 * k + 1 = (k - 1) * (3 * k - 1) by ring]
  rcases le_or_gt 1 k with h | h <;> nlinarith

private lemma two_sq_add_two_nonneg (m : ℤ) : 0 ≤ 2 * m ^ 2 + 2 * m := by
  rw [show 2 * m ^ 2 + 2 * m = 2 * m * (m + 1) by ring]
  rcases le_or_gt 0 m with h | h <;> nlinarith

private lemma tri_add_tri_pred (n : ℕ) : n * (n + 1) / 2 + n * (n - 1) / 2 = n ^ 2 := by
  have h1 : 2 * (n * (n + 1) / 2) = n * (n + 1) := two_mul_tri_nat n
  have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) := two_mul_tri_pred_nat n
  rcases n with _ | m
  · rfl
  · have h1' : 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) := by simpa using h1
    have h2' : 2 * ((m + 1) * m / 2) = (m + 1) * m := by simpa using h2
    have hm : (m + 1) * (m + 2) + (m + 1) * m = 2 * ((m + 1) ^ 2) := by ring
    change (m + 1) * (m + 2) / 2 + (m + 1) * m / 2 = (m + 1) ^ 2
    omega

private lemma jacobiTerm_neg_u_neg_ud {R : Type*} [CommRing R] (u d : R⟦X⟧) (n : ℤ) :
    jacobiTerm (-u) (-u * d) n =
      n.negOnePow • (u ^ (n.natAbs ^ 2) * d ^ (n * (n - 1) / 2).toNat) := by
  rw [show -u * d = -(u * d) by ring, jacobiTerm_neg_neg, Units.smul_def, zsmul_eq_mul,
    Int.coe_negOnePow]; congr 1
  cases n with
  | ofNat r =>
    have hto : ((r : ℤ) * ((r : ℤ) - 1) / 2).toNat = r * (r - 1) / 2 := by
      rcases r with _ | r'
      · rfl
      · rw [show ((r' + 1 : ℕ) : ℤ) * (((r' + 1 : ℕ) : ℤ) - 1) = ((r' + 1) * r' : ℕ) by
          push_cast; ring]; norm_cast
    simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast, Int.natAbs_natCast, hto, mul_pow]
    rw [← mul_assoc, ← pow_add, tri_add_tri_pred r]
  | negSucc r =>
    have hto : (Int.negSucc r * (Int.negSucc r - 1) / 2).toNat = (r + 1) * (r + 2) / 2 := by
      rw [Int.negSucc_eq, show (-(r + 1 : ℤ)) * (-(r + 1 : ℤ) - 1) = ((r + 1) * (r + 2) : ℕ) by
        push_cast; ring]; norm_cast
    simp only [jacobiTerm_negSucc, Int.natAbs_negSucc, Nat.succ_eq_add_one, hto, mul_pow]
    have hsq : r * (r + 1) / 2 + (r + 1) * (r + 2) / 2 = (r + 1) ^ 2 := by
      have h0 := tri_add_tri_pred (r + 1)
      rw [Nat.add_sub_cancel, show r + 1 + 1 = r + 2 by omega, Nat.mul_comm (r + 1) r,
        add_comm] at h0
      exact h0
    rw [← mul_assoc, ← pow_add, hsq]

private lemma jacobiTerm_neg_d_neg_u4d {R : Type*} [CommRing R] (u d : R⟦X⟧) (m : ℤ) :
    jacobiTerm (-d) (-u ^ 4 * d) (-m) =
      m.negOnePow • (u ^ (2 * m ^ 2 + 2 * m).toNat * d ^ (m.natAbs ^ 2)) := by
  rw [jacobiTerm_neg, show -u ^ 4 * d = -(u ^ 4 * d) by ring, jacobiTerm_neg_neg,
    Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow]; congr 1
  cases m with
  | ofNat r =>
    have h1 := two_mul_tri_nat r
    have hu : 4 * (r * (r + 1) / 2) = (2 * (r : ℤ) ^ 2 + 2 * (r : ℤ)).toNat := by
      rw [show (2 * (r : ℤ) ^ 2 + 2 * (r : ℤ)) = ((2 * r * (r + 1) : ℕ) : ℤ) by push_cast; ring,
        Int.toNat_natCast]
      linarith
    simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast, Int.natAbs_natCast, mul_pow, ← pow_mul, hu]
    rw [mul_assoc, ← pow_add, tri_add_tri_pred r]
  | negSucc r =>
    have h1 := two_mul_tri_nat r
    have hu : 4 * (r * (r + 1) / 2) = (2 * (Int.negSucc r) ^ 2 + 2 * Int.negSucc r).toNat := by
      rw [Int.negSucc_eq, show 2 * (-(r + 1 : ℤ)) ^ 2 + 2 * (-(r + 1 : ℤ)) =
        ((2 * r * (r + 1) : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
      linarith
    simp only [jacobiTerm_negSucc, Int.natAbs_negSucc, Nat.succ_eq_add_one, mul_pow, ← pow_mul, hu]
    have hsq : r * (r + 1) / 2 + (r + 1) * (r + 2) / 2 = (r + 1) ^ 2 := by
      have h0 := tri_add_tri_pred (r + 1)
      rw [Nat.add_sub_cancel, show r + 1 + 1 = r + 2 by omega, Nat.mul_comm (r + 1) r,
        add_comm] at h0
      exact h0
    rw [mul_assoc, ← pow_add, hsq]

private lemma d_exp_class_zero (k j : ℤ) :
    ((k + 2 * j) * (k + 2 * j - 1) / 2).toNat + (k - j).natAbs ^ 2 =
      pentagonal k + 2 * pentagonal j := by
  obtain ⟨a, ha⟩ := (Int.even_mul_pred_self (k + 2 * j)).two_dvd
  have ha0 : 0 ≤ a := by
    have : 0 ≤ (k + 2 * j) * (k + 2 * j - 1) := by
      rcases le_or_gt 1 (k + 2 * j) with h | h <;> nlinarith
    omega
  have hp1 := two_mul_natCast_pentagonal k; have hp2 := two_mul_natCast_pentagonal j
  rw [show (k + 2 * j) * (k + 2 * j - 1) / 2 = a by omega]
  refine Nat.cast_injective (R := ℤ) ?_
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.toNat_of_nonneg ha0,
    Nat.cast_pow, Int.natAbs_sq]; linarith

private lemma u_exp_class_zero (k j : ℤ) :
    (k + 2 * j).natAbs ^ 2 + (2 * (k - j) ^ 2 + 2 * (k - j)).toNat =
      (3 * k ^ 2 + 2 * k).toNat + 4 * pentagonal j := by
  have hp2 := two_mul_natCast_pentagonal j
  refine Nat.cast_injective (R := ℤ) ?_
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_pow, Int.natAbs_sq,
    Int.toNat_of_nonneg (two_sq_add_two_nonneg (k - j)),
    Int.toNat_of_nonneg (three_sq_add_two_nonneg k), Nat.cast_mul, Nat.cast_ofNat]; linarith

private lemma d_exp_class_one (k j : ℤ) :
    ((1 - k - 2 * j) * (1 - k - 2 * j - 1) / 2).toNat + (-k + j).natAbs ^ 2 =
      pentagonal k + 2 * pentagonal j := by
  rw [show (1 - k - 2 * j) * (1 - k - 2 * j - 1) = (k + 2 * j) * (k + 2 * j - 1) by ring,
    show (-k + j).natAbs = (k - j).natAbs by rw [show -k + j = -(k - j) by ring, Int.natAbs_neg]]
  exact d_exp_class_zero k j

private lemma u_exp_class_one (k j : ℤ) :
    (1 - k - 2 * j).natAbs ^ 2 + (2 * (-k + j) ^ 2 + 2 * (-k + j)).toNat =
      (3 * k ^ 2 - 4 * k + 1).toNat + 4 * pentagonal j := by
  have hp2 := two_mul_natCast_pentagonal j
  refine Nat.cast_injective (R := ℤ) ?_
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_pow, Int.natAbs_sq,
    Int.toNat_of_nonneg (two_sq_add_two_nonneg (-k + j)),
    Int.toNat_of_nonneg (three_sq_sub_four_add_one_nonneg k), Nat.cast_mul, Nat.cast_ofNat]
  linarith

private lemma d_exp_class_two_pair (k : ℤ) (r : ℕ) :
    ((k + 2 + 2 * (r : ℤ)) * (k + 2 + 2 * (r : ℤ) - 1) / 2).toNat + (k - (r : ℤ)).natAbs ^ 2 =
      ((k - 2 * (r : ℤ)) * (k - 2 * (r : ℤ) - 1) / 2).toNat + (k + 1 + (r : ℤ)).natAbs ^ 2 := by
  obtain ⟨a, ha⟩ := (Int.even_mul_pred_self (k + 2 + 2 * (r : ℤ))).two_dvd
  obtain ⟨b, hb⟩ := (Int.even_mul_pred_self (k - 2 * (r : ℤ))).two_dvd
  have ha0 : 0 ≤ a := by
    have : 0 ≤ (k + 2 + 2 * (r : ℤ)) * (k + 2 + 2 * (r : ℤ) - 1) := by
      rcases le_or_gt 1 (k + 2 + 2 * (r : ℤ)) with h | h <;> nlinarith
    omega
  have hb0 : 0 ≤ b := by
    have : 0 ≤ (k - 2 * (r : ℤ)) * (k - 2 * (r : ℤ) - 1) := by
      rcases le_or_gt 1 (k - 2 * (r : ℤ)) with h | h <;> nlinarith
    omega
  rw [show (k + 2 + 2 * (r : ℤ)) * (k + 2 + 2 * (r : ℤ) - 1) / 2 = a by omega,
    show (k - 2 * (r : ℤ)) * (k - 2 * (r : ℤ) - 1) / 2 = b by omega]
  refine Nat.cast_injective (R := ℤ) ?_
  rw [Nat.cast_add, Nat.cast_add, Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0, Nat.cast_pow,
    Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]; linarith

private lemma u_exp_class_two_pair (k : ℤ) (r : ℕ) :
    (k + 2 + 2 * (r : ℤ)).natAbs ^ 2 + (2 * (k - (r : ℤ)) ^ 2 + 2 * (k - (r : ℤ))).toNat =
      (k - 2 * (r : ℤ)).natAbs ^ 2 +
        (2 * (k + 1 + (r : ℤ)) ^ 2 + 2 * (k + 1 + (r : ℤ))).toNat := by
  refine Nat.cast_injective (R := ℤ) ?_
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq,
    Int.toNat_of_nonneg (two_sq_add_two_nonneg (k - (r : ℤ))),
    Int.toNat_of_nonneg (two_sq_add_two_nonneg (k + 1 + (r : ℤ)))]; ring

private lemma X_pow_dvd_quintuple_branch1 {R : Type*} [CommRing R] {u d : R⟦X⟧}
    (hud : PowerSeries.constantCoeff u = 0 ∨ PowerSeries.constantCoeff d = 0) :
    ∀ D : ℕ, ∃ s : Finset ℤ, ∀ k, k ∉ s →
      PowerSeries.X ^ (D + 1) ∣ u ^ (3 * k ^ 2 + 2 * k).toNat * d ^ pentagonal k := fun D ↦ by
  refine ⟨Finset.Icc (-(D + 2 : ℤ)) (D + 2), fun k hk ↦ ?_⟩
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  rcases hud with hu | hd
  · have hge : D + 1 ≤ (3 * k ^ 2 + 2 * k).toNat := by
      have : (D + 1 : ℤ) ≤ 3 * k ^ 2 + 2 * k := by rcases hk with h | h <;> nlinarith
      omega
    exact dvd_mul_of_dvd_left ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) hge).trans
      (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hu) _)) _
  · have hge : D + 1 ≤ pentagonal k := by
      have hp := two_mul_natCast_pentagonal k
      have : 2 * (D + 1 : ℤ) ≤ 2 * (pentagonal k : ℤ) := by rcases hk with h | h <;> nlinarith
      omega
    exact dvd_mul_of_dvd_right ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) hge).trans
      (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hd) _)) _

private lemma X_pow_dvd_quintuple_branch2 {R : Type*} [CommRing R] {u d : R⟦X⟧}
    (hud : PowerSeries.constantCoeff u = 0 ∨ PowerSeries.constantCoeff d = 0) :
    ∀ D : ℕ, ∃ s : Finset ℤ, ∀ k, k ∉ s →
      PowerSeries.X ^ (D + 1) ∣ u ^ (3 * k ^ 2 - 4 * k + 1).toNat * d ^ pentagonal k := fun D ↦ by
  refine ⟨Finset.Icc (-(D + 2 : ℤ)) (D + 2), fun k hk ↦ ?_⟩
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  rcases hud with hu | hd
  · have hge : D + 1 ≤ (3 * k ^ 2 - 4 * k + 1).toNat := by
      have : (D + 1 : ℤ) ≤ 3 * k ^ 2 - 4 * k + 1 := by rcases hk with h | h <;> nlinarith
      omega
    exact dvd_mul_of_dvd_left ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) hge).trans
      (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hu) _)) _
  · have hge : D + 1 ≤ pentagonal k := by
      have hp := two_mul_natCast_pentagonal k
      have : 2 * (D + 1 : ℤ) ≤ 2 * (pentagonal k : ℤ) := by rcases hk with h | h <;> nlinarith
      omega
    exact dvd_mul_of_dvd_right ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) hge).trans
      (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hd) _)) _

lemma hasSum_pentagonal_pow {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {q : R⟦X⟧} (hq : PowerSeries.constantCoeff q = 0) :
    HasSum (fun j : ℤ ↦ j.negOnePow • q ^ pentagonal j) (∏' n : ℕ, (1 - q ^ (n + 1))) := by
  have hXq := PowerSeries.X_dvd_iff.mpr hq
  have ha : PowerSeries.constantCoeff (-q) = 0 := by simp [hq]
  have hb : PowerSeries.constantCoeff (-(q ^ 2)) = 0 := by simp [hq]
  have hjtp := PowerSeries.jacobi_triple_product ha hb
  rw [show (-q) * -(q ^ 2) = q ^ 3 by ring] at hjtp
  have hsplit := PowerSeries.tprod_eq_prod_range_tprod_mul_add (m := 3) (NeZero.ne 3)
    (g := fun i : ℕ ↦ 1 - q ^ (i + 1)) fun D ↦ ⟨D + 1, fun i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) (by omega : D + 1 ≤ i + 1)).trans
        (pow_dvd_pow_of_dvd hXq (i + 1)))⟩
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at hsplit
  have hprod : (∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1))) * (∏' n : ℕ, (1 + (-q) * (q ^ 3) ^ n)) *
      (∏' n : ℕ, (1 + -(q ^ 2) * (q ^ 3) ^ n)) = ∏' n : ℕ, (1 - q ^ (n + 1)) := by
    rw [hsplit, show (∏' n : ℕ, (1 - q ^ (3 * n + 0 + 1))) = ∏' n : ℕ, (1 + (-q) * (q ^ 3) ^ n) from
        tprod_congr fun n ↦ by rw [add_zero, pow_succ', pow_mul]; ring,
      show (∏' n : ℕ, (1 - q ^ (3 * n + 1 + 1))) = ∏' n : ℕ, (1 + -(q ^ 2) * (q ^ 3) ^ n) from
        tprod_congr fun n ↦ by rw [show 3 * n + 1 + 1 = 3 * n + 2 by omega, pow_add, pow_mul]; ring,
      show (∏' n : ℕ, (1 - q ^ (3 * n + 2 + 1))) = ∏' n : ℕ, (1 - (q ^ 3) ^ (n + 1)) from
        tprod_congr fun n ↦ by rw [show 3 * n + 2 + 1 = 3 * (n + 1) by omega, pow_mul]]
    ring
  rw [hprod] at hjtp; rw [hjtp]
  refine (PowerSeries.hasSum_jacobiTerm ha hb).tsum_eq ▸
    (PowerSeries.hasSum_jacobiTerm ha hb).congr_fun fun j ↦ ?_
  rw [jacobiTerm_neg_neg, Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow]; congr 1
  have hp := two_mul_natCast_pentagonal j
  cases j with
  | ofNat r =>
    have h1 := two_mul_tri_nat r; have h2 := two_mul_tri_pred_nat r
    simp only [Int.ofNat_eq_natCast, jacobiTerm_natCast, ← pow_mul, ← pow_add]
    congr 1; apply Nat.cast_injective (R := ℤ)
    have hp' := two_mul_natCast_pentagonal r
    have heq' : r * (r + 1) / 2 + 2 * (r * (r - 1) / 2) = pentagonal (r : ℤ) := by
      rcases r with _ | r'
      · simp at hp' ⊢; omega
      · have h1' : 2 * ((r' + 1) * (r' + 2) / 2) = (r' + 1) * (r' + 2) := by simpa using h1
        have h2' : 2 * ((r' + 1) * r' / 2) = (r' + 1) * r' := by simpa using h2
        have h3 : (2 : ℤ) * ↑(pentagonal ((r' + 1 : ℕ) : ℤ)) =
            ↑(r' + 1) * (3 * ↑(r' + 1) - 1) := hp'
        have h4 : (2 : ℤ) * (↑((r' + 1) * (r' + 2) / 2) + 2 * ↑((r' + 1) * r' / 2)) =
            2 * ↑(pentagonal ((r' + 1 : ℕ) : ℤ)) := by
          have ha : (2 : ℤ) * ↑((r' + 1) * (r' + 2) / 2) = ↑(r' + 1) * ↑(r' + 2) := by
            exact_mod_cast h1'
          have hb : (2 : ℤ) * ↑((r' + 1) * r' / 2) = ↑(r' + 1) * ↑r' := by exact_mod_cast h2'
          push_cast at ha hb h3 ⊢; linarith
        change (r' + 1) * (r' + 2) / 2 + 2 * ((r' + 1) * r' / 2) = pentagonal ((r' + 1 : ℕ) : ℤ)
        omega
    exact congrArg Nat.cast heq'.symm
  | negSucc r =>
    have h1 := two_mul_tri_nat r; have h2 := two_mul_tri_nat (r + 1)
    simp only [jacobiTerm_negSucc, ← pow_mul, ← pow_add]
    congr 1; apply Nat.cast_injective (R := ℤ)
    have hp' := two_mul_natCast_pentagonal (Int.negSucc r)
    have heq' : r * (r + 1) / 2 + 2 * ((r + 1) * (r + 2) / 2) = pentagonal (Int.negSucc r) := by
      have ha : (2 : ℤ) * ↑(r * (r + 1) / 2) = ↑r * ↑(r + 1) := by exact_mod_cast h1
      have hb : (2 : ℤ) * ↑((r + 1) * (r + 2) / 2) = ↑(r + 1) * ↑(r + 2) := by exact_mod_cast h2
      have h3 : (2 : ℤ) * ↑(pentagonal (Int.negSucc r)) =
          -(r + 1 : ℤ) * (3 * -(r + 1 : ℤ) - 1) := by simpa [Int.negSucc_eq] using hp'
      have h4 : (2 : ℤ) * (↑(r * (r + 1) / 2) + 2 * ↑((r + 1) * (r + 2) / 2)) =
          2 * ↑(pentagonal (Int.negSucc r)) := by
        push_cast at ha hb h3 ⊢; linarith
      omega
    exact congrArg Nat.cast heq'.symm

/-- Summability of the first bilateral quintuple-product branch in `R⟦X⟧`. -/
theorem summable_quintuple_branch_left {R : Type*} [CommRing R] [TopologicalSpace R]
    {u d : R⟦X⟧} (hud : PowerSeries.constantCoeff u = 0 ∨ PowerSeries.constantCoeff d = 0) :
    Summable fun k : ℤ ↦ u ^ (3 * k ^ 2 + 2 * k).toNat * d ^ pentagonal k :=
  (hasSum_of_X_pow_dvd_compl (X_pow_dvd_quintuple_branch1 hud)).summable

/-- Summability of the second bilateral quintuple-product branch in `R⟦X⟧`. -/
theorem summable_quintuple_branch_right {R : Type*} [CommRing R] [TopologicalSpace R]
    {u d : R⟦X⟧} (hud : PowerSeries.constantCoeff u = 0 ∨ PowerSeries.constantCoeff d = 0) :
    Summable fun k : ℤ ↦ u ^ (3 * k ^ 2 - 4 * k + 1).toNat * d ^ pentagonal k :=
  (hasSum_of_X_pow_dvd_compl (X_pow_dvd_quintuple_branch2 hud)).summable

private lemma hasSum_sum_zero_of_X_pow_dvd {R α β : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {f : α → R⟦X⟧} {g : β → R⟦X⟧} {A B : R⟦X⟧} (hA : HasSum f A) (hB : HasSum g B)
    (hf : ∀ d : ℕ, ∃ s₁ : Finset α, ∀ i, i ∉ s₁ → PowerSeries.X ^ (d + 1) ∣ f i)
    (hg : ∀ d : ℕ, ∃ s₂ : Finset β, ∀ j, j ∉ s₂ → PowerSeries.X ^ (d + 1) ∣ g j) :
    HasSum (Sum.elim f g) (A + B) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  obtain ⟨s₁, hs₁⟩ := hf d; obtain ⟨s₂, hs₂⟩ := hg d
  have hdA : PowerSeries.coeff d A = PowerSeries.coeff d (∑ i ∈ s₁, f i) := by
    refine ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff R).mp hA d).unique ?_
    rw [map_sum]
    exact hasSum_sum_of_ne_finset_zero fun i hi ↦
      PowerSeries.X_pow_dvd_iff.mp (hs₁ i hi) d (Nat.lt_succ_self d)
  have hdB : PowerSeries.coeff d B = PowerSeries.coeff d (∑ j ∈ s₂, g j) := by
    refine ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff R).mp hB d).unique ?_
    rw [map_sum]
    exact hasSum_sum_of_ne_finset_zero fun j hj ↦
      PowerSeries.X_pow_dvd_iff.mp (hs₂ j hj) d (Nat.lt_succ_self d)
  have hsum_eq : PowerSeries.coeff d A + PowerSeries.coeff d B =
      ∑ x ∈ s₁.disjSum s₂, PowerSeries.coeff d (Sum.elim f g x) := by
    rw [hdA, hdB, map_sum, map_sum,
      Finset.sum_disjSum s₁ s₂ (fun x : α ⊕ β ↦ PowerSeries.coeff d (Sum.elim f g x))]; rfl
  rw [map_add, hsum_eq]
  exact hasSum_sum_of_ne_finset_zero fun x hx ↦ by
    cases x with
    | inl i =>
      exact PowerSeries.X_pow_dvd_iff.mp
        (hs₁ i fun hi ↦ hx (Finset.inl_mem_disjSum.mpr hi)) d (Nat.lt_succ_self d)
    | inr j =>
      exact PowerSeries.X_pow_dvd_iff.mp
        (hs₂ j fun hj ↦ hx (Finset.inr_mem_disjSum.mpr hj)) d (Nat.lt_succ_self d)

private lemma hasSum_neg_of_X_pow_dvd {R α : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {f : α → R⟦X⟧} {A : R⟦X⟧} (hA : HasSum f A)
    (hf : ∀ d : ℕ, ∃ s : Finset α, ∀ i, i ∉ s → PowerSeries.X ^ (d + 1) ∣ f i) :
    HasSum (-f) (-A) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  obtain ⟨s, hs⟩ := hf d
  have hdA : PowerSeries.coeff d A = PowerSeries.coeff d (∑ i ∈ s, f i) := by
    refine ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff R).mp hA d).unique ?_
    rw [map_sum]
    exact hasSum_sum_of_ne_finset_zero fun i hi ↦
      PowerSeries.X_pow_dvd_iff.mp (hs i hi) d (Nat.lt_succ_self d)
  rw [map_neg, hdA, ← map_neg, ← Finset.sum_neg_distrib, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun i hi ↦ by
    change PowerSeries.coeff d (-(f i)) = 0
    rw [map_neg, PowerSeries.X_pow_dvd_iff.mp (hs i hi) d (Nat.lt_succ_self d), neg_zero]

private lemma tsum_sub_of_X_pow_dvd {R α : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {f g : α → R⟦X⟧} {A B : R⟦X⟧} (hA : HasSum f A) (hB : HasSum g B)
    (hf : ∀ d : ℕ, ∃ s₁ : Finset α, ∀ i, i ∉ s₁ → PowerSeries.X ^ (d + 1) ∣ f i)
    (hg : ∀ d : ℕ, ∃ s₂ : Finset α, ∀ i, i ∉ s₂ → PowerSeries.X ^ (d + 1) ∣ g i) :
    HasSum (fun i ↦ f i - g i) (A - B) := by
  classical
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  obtain ⟨s₁, hs₁⟩ := hf d; obtain ⟨s₂, hs₂⟩ := hg d
  have hdA : PowerSeries.coeff d A = PowerSeries.coeff d (∑ i ∈ s₁ ∪ s₂, f i) := by
    refine ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff R).mp hA d).unique ?_
    rw [map_sum]
    exact hasSum_sum_of_ne_finset_zero fun i hi ↦
      PowerSeries.X_pow_dvd_iff.mp (hs₁ i fun h ↦ hi (Finset.mem_union_left s₂ h))
        d (Nat.lt_succ_self d)
  have hdB : PowerSeries.coeff d B = PowerSeries.coeff d (∑ i ∈ s₁ ∪ s₂, g i) := by
    refine ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff R).mp hB d).unique ?_
    rw [map_sum]
    exact hasSum_sum_of_ne_finset_zero fun i hi ↦
      PowerSeries.X_pow_dvd_iff.mp (hs₂ i fun h ↦ hi (Finset.mem_union_right s₁ h))
        d (Nat.lt_succ_self d)
  rw [map_sub, hdA, hdB, ← map_sub, ← Finset.sum_sub_distrib, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun i hi ↦ by
    change PowerSeries.coeff d (f i - g i) = 0
    rw [map_sub, PowerSeries.X_pow_dvd_iff.mp (hs₁ i fun h ↦ hi (Finset.mem_union_left s₂ h))
        d (Nat.lt_succ_self d),
      PowerSeries.X_pow_dvd_iff.mp (hs₂ i fun h ↦ hi (Finset.mem_union_right s₁ h))
        d (Nat.lt_succ_self d), sub_self]

private lemma ring_four_assoc {R : Type*} [CommRing R] (s1 s2 u1 u2 d1 d2 : R) :
    (s1 * (u1 * d1)) * (s2 * (u2 * d2)) = (s1 * s2) * ((u1 * u2) * (d1 * d2)) := by
  ring

private lemma quintuple_pair_neg {R : Type*} [CommRing R] (u d : R⟦X⟧) (k : ℤ) (r : ℕ) :
    jacobiTerm (-u) (-u * d) (k - 2 * (r : ℤ)) *
        jacobiTerm (-d) (-u ^ 4 * d) (-(k + 1 + (r : ℤ))) =
      -(jacobiTerm (-u) (-u * d) (k + 2 + 2 * (r : ℤ)) *
        jacobiTerm (-d) (-u ^ 4 * d) (-(k - (r : ℤ)))) := by
  rw [jacobiTerm_neg_u_neg_ud, jacobiTerm_neg_d_neg_u4d,
    jacobiTerm_neg_u_neg_ud, jacobiTerm_neg_d_neg_u4d,
    Units.smul_def, Units.smul_def, Units.smul_def, Units.smul_def,
    zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
  have hsign : ((k - 2 * (r : ℤ)).negOnePow * (k + 1 + (r : ℤ)).negOnePow : ℤˣ) =
      -((k + 2 + 2 * (r : ℤ)).negOnePow * (k - (r : ℤ)).negOnePow) := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_add,
      show (k - 2 * (r : ℤ) + (k + 1 + (r : ℤ))).negOnePow =
        (1 + (k + 2 + 2 * (r : ℤ) + (k - (r : ℤ)))).negOnePow from
        (Int.negOnePow_eq_iff _ _).mpr ⟨-(r : ℤ) - 1, by omega⟩,
      Int.negOnePow_add, Int.negOnePow_one, neg_one_mul]
  have hs : (((k - 2 * (r : ℤ)).negOnePow : ℤ) : R⟦X⟧) *
      (((k + 1 + (r : ℤ)).negOnePow : ℤ) : R⟦X⟧) =
      -((((k + 2 + 2 * (r : ℤ)).negOnePow : ℤ) : R⟦X⟧) *
        (((k - (r : ℤ)).negOnePow : ℤ) : R⟦X⟧)) := by
    have := congrArg (fun x : ℤˣ ↦ ((x : ℤ) : R⟦X⟧)) hsign
    simpa only [Units.val_mul, Units.val_neg, Int.cast_mul, Int.cast_neg] using this
  have hu_eq : u ^ (k - 2 * (r : ℤ)).natAbs ^ 2 *
      u ^ (2 * (k + 1 + (r : ℤ)) ^ 2 + 2 * (k + 1 + (r : ℤ))).toNat =
    u ^ (k + 2 + 2 * (r : ℤ)).natAbs ^ 2 * u ^ (2 * (k - (r : ℤ)) ^ 2 + 2 * (k - (r : ℤ))).toNat :=
    by rw [← pow_add, ← pow_add, u_exp_class_two_pair]
  have hd_eq : d ^ ((k - 2 * (r : ℤ)) * (k - 2 * (r : ℤ) - 1) / 2).toNat *
      d ^ (k + 1 + (r : ℤ)).natAbs ^ 2 =
    d ^ ((k + 2 + 2 * (r : ℤ)) * (k + 2 + 2 * (r : ℤ) - 1) / 2).toNat *
      d ^ (k - (r : ℤ)).natAbs ^ 2 := by rw [← pow_add, ← pow_add, d_exp_class_two_pair]
  rw [ring_four_assoc, hs, hu_eq, hd_eq, neg_mul, ← ring_four_assoc]

private lemma quintuple_S0_eq {R : Type*} [CommRing R] (u d : R⟦X⟧) (k j : ℤ) :
    jacobiTerm (-u) (-u * d) (k + 2 * j) * jacobiTerm (-d) (-u ^ 4 * d) (-(k - j)) =
      (u ^ (3 * k ^ 2 + 2 * k).toNat * d ^ pentagonal k) *
        (j.negOnePow • ((u ^ 2 * d) ^ 2) ^ pentagonal j) := by
  rw [jacobiTerm_neg_u_neg_ud, jacobiTerm_neg_d_neg_u4d]
  have hsign : (k + 2 * j).negOnePow * (k - j).negOnePow = j.negOnePow := by
    rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨k, by omega⟩
  rw [Units.smul_def, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul,
    show (u ^ 2 * d) ^ 2 = u ^ 4 * d ^ 2 by ring, mul_pow, ← pow_mul, ← pow_mul]
  have hu : u ^ (k + 2 * j).natAbs ^ 2 * u ^ (2 * (k - j) ^ 2 + 2 * (k - j)).toNat =
      u ^ (3 * k ^ 2 + 2 * k).toNat * u ^ (4 * pentagonal j) := by
    rw [← pow_add, ← pow_add, u_exp_class_zero k j]
  have hd : d ^ ((k + 2 * j) * (k + 2 * j - 1) / 2).toNat * d ^ (k - j).natAbs ^ 2 =
      d ^ pentagonal k * d ^ (2 * pentagonal j) := by
    rw [← pow_add, ← pow_add, d_exp_class_zero k j]
  have hs : (((k + 2 * j).negOnePow : ℤ) : R⟦X⟧) * (((k - j).negOnePow : ℤ) : R⟦X⟧) =
      ((j.negOnePow : ℤ) : R⟦X⟧) := by
    rw [← Int.cast_mul, ← Units.val_mul, hsign]
  have hmul : (((k + 2 * j).negOnePow : ℤ) : R⟦X⟧) *
        (u ^ (k + 2 * j).natAbs ^ 2 * d ^ ((k + 2 * j) * (k + 2 * j - 1) / 2).toNat) *
        ((((k - j).negOnePow : ℤ) : R⟦X⟧) *
          (u ^ (2 * (k - j) ^ 2 + 2 * (k - j)).toNat * d ^ (k - j).natAbs ^ 2)) =
      ((((k + 2 * j).negOnePow : ℤ) : R⟦X⟧) * (((k - j).negOnePow : ℤ) : R⟦X⟧)) *
        ((u ^ (k + 2 * j).natAbs ^ 2 * u ^ (2 * (k - j) ^ 2 + 2 * (k - j)).toNat) *
          (d ^ ((k + 2 * j) * (k + 2 * j - 1) / 2).toNat * d ^ (k - j).natAbs ^ 2)) := by ring
  rw [hmul, hs, hu, hd]; ring

private lemma quintuple_S1_eq {R : Type*} [CommRing R] (u d : R⟦X⟧) (k j : ℤ) :
    jacobiTerm (-u) (-u * d) (1 - k - 2 * j) * jacobiTerm (-d) (-u ^ 4 * d) (-(-k + j)) =
      -((u ^ (3 * k ^ 2 - 4 * k + 1).toNat * d ^ pentagonal k) *
        (j.negOnePow • ((u ^ 2 * d) ^ 2) ^ pentagonal j)) := by
  rw [jacobiTerm_neg_u_neg_ud, jacobiTerm_neg_d_neg_u4d]
  have hsign : ((1 - k - 2 * j).negOnePow * (-k + j).negOnePow : ℤˣ) = -j.negOnePow := by
    rw [← Int.negOnePow_add,
      show (1 - k - 2 * j + (-k + j)).negOnePow = (1 + j).negOnePow from
        (Int.negOnePow_eq_iff _ _).mpr ⟨-k - j, by omega⟩,
      Int.negOnePow_add, Int.negOnePow_one, neg_one_mul]
  have hs : (((1 - k - 2 * j).negOnePow : ℤ) : R⟦X⟧) *
      (((-k + j).negOnePow : ℤ) : R⟦X⟧) = -((j.negOnePow : ℤ) : R⟦X⟧) := by
    have := congrArg (fun x : ℤˣ ↦ ((x : ℤ) : R⟦X⟧)) hsign
    simpa only [Units.val_mul, Units.val_neg, Int.cast_mul, Int.cast_neg] using this
  rw [Units.smul_def, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul,
    show (u ^ 2 * d) ^ 2 = u ^ 4 * d ^ 2 by ring, mul_pow, ← pow_mul, ← pow_mul]
  have hu : u ^ (1 - k - 2 * j).natAbs ^ 2 * u ^ (2 * (-k + j) ^ 2 + 2 * (-k + j)).toNat =
      u ^ (3 * k ^ 2 - 4 * k + 1).toNat * u ^ (4 * pentagonal j) := by
    rw [← pow_add, ← pow_add, u_exp_class_one k j]
  have hd : d ^ ((1 - k - 2 * j) * (1 - k - 2 * j - 1) / 2).toNat * d ^ (-k + j).natAbs ^ 2 =
      d ^ pentagonal k * d ^ (2 * pentagonal j) := by
    rw [← pow_add, ← pow_add, d_exp_class_one k j]
  have hmul : (((1 - k - 2 * j).negOnePow : ℤ) : R⟦X⟧) *
        (u ^ (1 - k - 2 * j).natAbs ^ 2 *
          d ^ ((1 - k - 2 * j) * (1 - k - 2 * j - 1) / 2).toNat) *
        ((((-k + j).negOnePow : ℤ) : R⟦X⟧) *
          (u ^ (2 * (-k + j) ^ 2 + 2 * (-k + j)).toNat * d ^ (-k + j).natAbs ^ 2)) =
      ((((1 - k - 2 * j).negOnePow : ℤ) : R⟦X⟧) * (((-k + j).negOnePow : ℤ) : R⟦X⟧)) *
        ((u ^ (1 - k - 2 * j).natAbs ^ 2 * u ^ (2 * (-k + j) ^ 2 + 2 * (-k + j)).toNat) *
          (d ^ ((1 - k - 2 * j) * (1 - k - 2 * j - 1) / 2).toNat * d ^ (-k + j).natAbs ^ 2)) := by
    ring
  rw [hmul, hs, hu, hd]; ring

/-- **General Formal Quintuple Product Identity** in `R⟦X⟧`: for `u, d : R⟦X⟧` satisfying
`constantCoeff u = 0 ∨ constantCoeff d = 0` and $q = u^2 d$,
$(q; q)_\infty (u; q)_\infty (u d; q)_\infty (u^4 d; q^2)_\infty (d; q^2)_\infty =
\sum_{k \in \mathbb{Z}} (u^{3k^2 + 2k} - u^{3k^2 - 4k + 1}) d^{k(3k-1)/2}$. -/
theorem tprod_quintuple_product {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {u d : R⟦X⟧} (hud : PowerSeries.constantCoeff u = 0 ∨ PowerSeries.constantCoeff d = 0) :
    let q : R⟦X⟧ := u ^ 2 * d
    (∏' n : ℕ, (1 - q ^ (n + 1))) * (∏' n : ℕ, (1 - u * q ^ n)) *
        (∏' n : ℕ, (1 - (u * d) * q ^ n)) * (∏' n : ℕ, (1 - (u ^ 4 * d) * (q ^ 2) ^ n)) *
        (∏' n : ℕ, (1 - d * (q ^ 2) ^ n)) =
      ∑' k : ℤ, (u ^ (3 * k ^ 2 + 2 * k).toNat - u ^ (3 * k ^ 2 - 4 * k + 1).toNat) *
        d ^ pentagonal k := by
  intro q
  have hcc_ud : PowerSeries.constantCoeff (u * d) = 0 := by rcases hud with h | h <;> simp [h]
  have hcc_q : PowerSeries.constantCoeff q = 0 := by
    dsimp only [q]; rcases hud with h | h <;> simp [h]
  have hcc_q2 : PowerSeries.constantCoeff (q ^ 2) = 0 := by simp [hcc_q]
  set P2 : R⟦X⟧ := ∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))
  have hunit_P2 : IsUnit P2 := by
    rw [show P2 = ∏' n : ℕ, (1 - (q ^ 2) * (q ^ 2) ^ n) from tprod_congr fun n ↦ by rw [pow_succ']]
    exact PowerSeries.isUnit_tprod_one_sub_mul_pow hcc_q2 hcc_q2
  refine hunit_P2.mul_right_cancel ?_
  have hb1 : PowerSeries.constantCoeff (-u * d) = 0 := by rw [neg_mul, map_neg, hcc_ud, neg_zero]
  have hb2 : PowerSeries.constantCoeff (-u ^ 4 * d) = 0 := by rcases hud with h | h <;> simp [h]
  have hJ1 := jacobi_triple_product_right (a := -u) hb1
  have hJ2 := jacobi_triple_product_right (a := -d) hb2
  rw [show (-u) * (-u * d) = q by dsimp only [q]; ring] at hJ1
  rw [show (-d) * (-u ^ 4 * d) = q ^ 2 by dsimp only [q]; ring] at hJ2
  let f1 : ℤ → R⟦X⟧ := jacobiTerm (-u) (-u * d)
  let f2 : ℤ → R⟦X⟧ := fun m ↦ jacobiTerm (-d) (-u ^ 4 * d) (-m)
  have hf1_sum : HasSum f1 (∑' n : ℤ, f1 n) :=
    (hasSum_jacobiTerm_of_right (a := -u) hb1).tsum_eq ▸ hasSum_jacobiTerm_of_right hb1
  have hf2_sum : HasSum f2 (∑' m : ℤ, jacobiTerm (-d) (-u ^ 4 * d) m) := by
    have h0 : HasSum (jacobiTerm (-d) (-u ^ 4 * d)) (∑' m : ℤ, jacobiTerm (-d) (-u ^ 4 * d) m) :=
      (hasSum_jacobiTerm_of_right (a := -d) hb2).tsum_eq ▸
        hasSum_jacobiTerm_of_right (a := -d) hb2
    exact (Equiv.neg ℤ).hasSum_iff.mpr h0
  have hprod_sum := hasSum_mul_of_X_pow_dvd hf1_sum hf2_sum
    (fun D ↦ ⟨Finset.Icc (-(D : ℤ)) (D + 1), fun _ hn ↦ X_pow_dvd_jacobiTerm_of_right hb1 hn⟩)
    (fun D ↦ ⟨Finset.Icc (-(D + 1 : ℤ)) D, fun _ hm ↦ X_pow_dvd_jacobiTerm_of_right hb2 <| by
      rw [Finset.mem_Icc] at hm ⊢; omega⟩)
  have hLHS : ((∏' n : ℕ, (1 - q ^ (n + 1))) * (∏' n : ℕ, (1 - u * q ^ n)) *
        (∏' n : ℕ, (1 - (u * d) * q ^ n)) * (∏' n : ℕ, (1 - (u ^ 4 * d) * (q ^ 2) ^ n)) *
        (∏' n : ℕ, (1 - d * (q ^ 2) ^ n))) * P2 =
      (∑' n : ℤ, f1 n) * (∑' m : ℤ, jacobiTerm (-d) (-u ^ 4 * d) m) := by
    rw [show (∏' n : ℕ, (1 - u * q ^ n)) = ∏' n : ℕ, (1 + (-u) * q ^ n) from
        tprod_congr fun _ ↦ by ring,
      show (∏' n : ℕ, (1 - (u * d) * q ^ n)) = ∏' n : ℕ, (1 + (-u * d) * q ^ n) from
        tprod_congr fun _ ↦ by ring,
      show (∏' n : ℕ, (1 - d * (q ^ 2) ^ n)) = ∏' n : ℕ, (1 + (-d) * (q ^ 2) ^ n) from
        tprod_congr fun _ ↦ by ring,
      show (∏' n : ℕ, (1 - (u ^ 4 * d) * (q ^ 2) ^ n)) = ∏' n : ℕ, (1 + (-u ^ 4 * d) * (q ^ 2) ^ n)
        from tprod_congr fun _ ↦ by ring, ← hJ1, ← hJ2]; dsimp only [P2]; ring
  let g1 : ℤ → R⟦X⟧ := fun k ↦ u ^ (3 * k ^ 2 + 2 * k).toNat * d ^ pentagonal k
  let g2 : ℤ → R⟦X⟧ := fun k ↦ u ^ (3 * k ^ 2 - 4 * k + 1).toNat * d ^ pentagonal k
  let gp : ℤ → R⟦X⟧ := fun j ↦ j.negOnePow • (q ^ 2) ^ pentagonal j
  have hg1 := (summable_quintuple_branch_left hud).hasSum
  have hg2 := (summable_quintuple_branch_right hud).hasSum
  have hgp := hasSum_pentagonal_pow hcc_q2
  have hgp_dvd : ∀ D : ℕ, ∃ s : Finset ℤ, ∀ j, j ∉ s → PowerSeries.X ^ (D + 1) ∣ gp j :=
    fun D ↦ ⟨Finset.Icc (-(D + 1 : ℤ)) (D + 1), fun j hj ↦ by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
      have hge : D + 1 ≤ pentagonal j := by
        have hp := two_mul_natCast_pentagonal j
        have : 2 * (D + 1 : ℤ) ≤ 2 * (pentagonal j : ℤ) := by rcases hj with h | h <;> nlinarith
        omega
      dsimp only [gp]; rw [Units.smul_def, zsmul_eq_mul]
      exact dvd_mul_of_dvd_right ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) hge).trans
        (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hcc_q2) _)) _⟩
  let S0 : ℤ × ℤ → R⟦X⟧ := fun p ↦ f1 (p.1 + 2 * p.2) * f2 (p.1 - p.2)
  let S1 : ℤ × ℤ → R⟦X⟧ := fun p ↦ f1 (1 - p.1 - 2 * p.2) * f2 (-p.1 + p.2)
  have hS0_eq : ∀ k j : ℤ, S0 (k, j) = g1 k * gp j := fun k j ↦ quintuple_S0_eq u d k j
  have hS1_eq : ∀ k j : ℤ, S1 (k, j) = -(g2 k * gp j) := fun k j ↦ quintuple_S1_eq u d k j
  have hS0_dvd : ∀ D : ℕ, ∃ s : Finset (ℤ × ℤ), ∀ p, p ∉ s → PowerSeries.X ^ (D + 1) ∣ S0 p :=
    fun D ↦ by
      obtain ⟨s₁, hs₁⟩ := X_pow_dvd_quintuple_branch1 hud D
      obtain ⟨s₂, hs₂⟩ := hgp_dvd D
      refine ⟨s₁ ×ˢ s₂, fun ⟨k, j⟩ hp ↦ ?_⟩
      rw [hS0_eq k j]; rw [Finset.mem_product, not_and_or] at hp
      exact hp.elim (fun h1 ↦ dvd_mul_of_dvd_left (hs₁ k h1) _)
        (fun h2 ↦ dvd_mul_of_dvd_right (hs₂ j h2) _)
  have hS0 : HasSum S0 ((∑' k : ℤ, g1 k) * P2) :=
    (hasSum_mul_of_X_pow_dvd hg1 hgp (X_pow_dvd_quintuple_branch1 hud) hgp_dvd).congr_fun
      fun ⟨k, j⟩ ↦ quintuple_S0_eq u d k j
  have hS1_dvd : ∀ D : ℕ, ∃ s : Finset (ℤ × ℤ), ∀ p, p ∉ s → PowerSeries.X ^ (D + 1) ∣ S1 p :=
    fun D ↦ by
      obtain ⟨s₁, hs₁⟩ := X_pow_dvd_quintuple_branch2 hud D
      obtain ⟨s₂, hs₂⟩ := hgp_dvd D
      refine ⟨s₁ ×ˢ s₂, fun ⟨k, j⟩ hp ↦ ?_⟩
      rw [hS1_eq k j, dvd_neg]; rw [Finset.mem_product, not_and_or] at hp
      exact hp.elim (fun h1 ↦ dvd_mul_of_dvd_left (hs₁ k h1) _)
        (fun h2 ↦ dvd_mul_of_dvd_right (hs₂ j h2) _)
  have hS1 : HasSum S1 (-((∑' k : ℤ, g2 k) * P2)) := by
    have hmul := hasSum_mul_of_X_pow_dvd hg2 hgp (X_pow_dvd_quintuple_branch2 hud) hgp_dvd
    refine (hasSum_neg_of_X_pow_dvd hmul fun D ↦ ?_).congr_fun fun ⟨k, j⟩ ↦ ?_
    · obtain ⟨s₁, hs₁⟩ := X_pow_dvd_quintuple_branch2 hud D; obtain ⟨s₂, hs₂⟩ := hgp_dvd D
      refine ⟨s₁ ×ˢ s₂, fun ⟨k, j⟩ hp ↦ ?_⟩
      rw [Finset.mem_product, not_and_or] at hp
      exact hp.elim (fun h1 ↦ dvd_mul_of_dvd_left (hs₁ k h1) _)
        (fun h2 ↦ dvd_mul_of_dvd_right (hs₂ j h2) _)
    · exact quintuple_S1_eq u d k j
  let h_pair1 : ℤ × ℕ → R⟦X⟧ := fun p ↦ f1 (p.1 + 2 + 2 * (p.2 : ℤ)) * f2 (p.1 - (p.2 : ℤ))
  let h_pair2 : ℤ × ℕ → R⟦X⟧ := fun p ↦ f1 (p.1 - 2 * (p.2 : ℤ)) * f2 (p.1 + 1 + (p.2 : ℤ))
  have hpair_neg : h_pair2 = -h_pair1 := by
    funext ⟨k, r⟩
    exact quintuple_pair_neg u d k r
  have hpair1_dvd : ∀ D : ℕ, ∃ s : Finset (ℤ × ℕ),
      ∀ p, p ∉ s → PowerSeries.X ^ (D + 1) ∣ h_pair1 p := fun D ↦ by
    refine ⟨Finset.Icc (-(3 * (D + 2) : ℤ)) (3 * (D + 2)) ×ˢ Finset.range (2 * D + 6),
      fun ⟨k, r⟩ hkr ↦ ?_⟩
    by_cases h1 : k + 2 + 2 * (r : ℤ) ∈ Finset.Icc (-(D : ℤ)) (D + 1)
    · by_cases h2 : k - (r : ℤ) ∈ Finset.Icc (-(D + 1 : ℤ)) D
      · exfalso; apply hkr; rw [Finset.mem_Icc] at h1 h2
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]; omega
      · exact dvd_mul_of_dvd_right
          (X_pow_dvd_jacobiTerm_of_right hb2 (by rw [Finset.mem_Icc] at h2 ⊢; omega)) _
    · exact dvd_mul_of_dvd_left (X_pow_dvd_jacobiTerm_of_right hb1 h1) _
  have hpair1_sum : Summable h_pair1 := (hasSum_of_X_pow_dvd_compl hpair1_dvd).summable
  have hpair2_dvd : ∀ D : ℕ, ∃ s : Finset (ℤ × ℕ),
      ∀ p, p ∉ s → PowerSeries.X ^ (D + 1) ∣ (-h_pair1) p := fun D ↦ by
    obtain ⟨s, hs⟩ := hpair1_dvd D
    exact ⟨s, fun p hp ↦ by rw [Pi.neg_apply, dvd_neg]; exact hs p hp⟩
  have hS2 : HasSum (Sum.elim h_pair1 h_pair2) 0 := by
    rw [← add_neg_cancel (∑' p, h_pair1 p), hpair_neg]
    exact hasSum_sum_zero_of_X_pow_dvd hpair1_sum.hasSum
      (hasSum_neg_of_X_pow_dvd hpair1_sum.hasSum hpair1_dvd) hpair1_dvd hpair2_dvd
  have hS01_dvd : ∀ D : ℕ, ∃ s : Finset ((ℤ × ℤ) ⊕ (ℤ × ℤ)),
      ∀ x, x ∉ s → PowerSeries.X ^ (D + 1) ∣ Sum.elim S0 S1 x := fun D ↦ by
    obtain ⟨s₁, hs₁⟩ := hS0_dvd D; obtain ⟨s₂, hs₂⟩ := hS1_dvd D
    refine ⟨s₁.disjSum s₂, fun x hx ↦ ?_⟩
    cases x with
    | inl p => exact hs₁ p (fun h ↦ hx (Finset.inl_mem_disjSum.mpr h))
    | inr p => exact hs₂ p (fun h ↦ hx (Finset.inr_mem_disjSum.mpr h))
  have hS2_dvd : ∀ D : ℕ, ∃ s : Finset ((ℤ × ℕ) ⊕ (ℤ × ℕ)),
      ∀ x, x ∉ s → PowerSeries.X ^ (D + 1) ∣ Sum.elim h_pair1 h_pair2 x := fun D ↦ by
    obtain ⟨s₁, hs₁⟩ := hpair1_dvd D; obtain ⟨s₂, hs₂⟩ := hpair2_dvd D
    refine ⟨s₁.disjSum s₂, fun x hx ↦ ?_⟩
    cases x with
    | inl p => exact hs₁ p (fun h ↦ hx (Finset.inl_mem_disjSum.mpr h))
    | inr p => rw [hpair_neg]; exact hs₂ p (fun h ↦ hx (Finset.inr_mem_disjSum.mpr h))
  have htotal : HasSum ((fun p : ℤ × ℤ ↦ f1 p.1 * f2 p.2) ∘ quintupleSplitEquiv)
      (((∑' k : ℤ, g1 k) - (∑' k : ℤ, g2 k)) * P2) := by
    have hcomb := hasSum_sum_zero_of_X_pow_dvd
      (hasSum_sum_zero_of_X_pow_dvd hS0 hS1 hS0_dvd hS1_dvd) hS2 hS01_dvd hS2_dvd
    rw [add_zero, ← sub_eq_add_neg, ← sub_mul] at hcomb
    refine hcomb.congr_fun ?_
    rintro ((⟨k, j⟩ | ⟨k, j⟩) | (⟨k, r⟩ | ⟨k, r⟩)) <;> rfl
  rw [hLHS, hprod_sum.unique (quintupleSplitEquiv.hasSum_iff.mp htotal)]
  congr 1
  have hsub := tsum_sub_of_X_pow_dvd hg1 hg2
    (X_pow_dvd_quintuple_branch1 hud) (X_pow_dvd_quintuple_branch2 hud)
  rw [← hsub.tsum_eq]
  exact tsum_congr fun k ↦ (sub_mul _ _ _).symm

/-- **Single-base $q$-Pochhammer product factorization** of the formal quintuple product: for
`constantCoeff x = 0` and `constantCoeff y = 0` with $q = x^2 y$,
$Q(-x, y) \cdot (x; q)_\infty (x y; q)_\infty = (q; q)_\infty (x^2; q)_\infty (y; q)_\infty$. -/
theorem tprod_quintuple_mul_eq {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    {x y : R⟦X⟧} (hx : PowerSeries.constantCoeff x = 0)
    (hy : PowerSeries.constantCoeff y = 0) :
    let q : R⟦X⟧ := x ^ 2 * y
    ((∏' n : ℕ, (1 - q ^ (n + 1))) * (∏' n : ℕ, (1 + x * q ^ n)) *
        (∏' n : ℕ, (1 + (x * y) * q ^ n)) * (∏' n : ℕ, (1 - (x ^ 4 * y) * (q ^ 2) ^ n)) *
        (∏' n : ℕ, (1 - y * (q ^ 2) ^ n))) *
      ((∏' n : ℕ, (1 - x * q ^ n)) * (∏' n : ℕ, (1 - (x * y) * q ^ n))) =
      (∏' n : ℕ, (1 - q ^ (n + 1))) * (∏' n : ℕ, (1 - x ^ 2 * q ^ n)) *
        (∏' n : ℕ, (1 - y * q ^ n)) := by
  intro q; have hq : PowerSeries.constantCoeff q = 0 := by simp [q, hx, hy]
  have hdvd_pm : ∀ (c r : R⟦X⟧), PowerSeries.constantCoeff r = 0 →
      (∀ d : ℕ, ∃ B : ℕ, ∀ i, B ≤ i → PowerSeries.X ^ (d + 1) ∣ (1 + c * r ^ i) - 1) ∧
      (∀ d : ℕ, ∃ B : ℕ, ∀ i, B ≤ i → PowerSeries.X ^ (d + 1) ∣ (1 - c * r ^ i) - 1) := by
    intro c r hr; have hXr := PowerSeries.X_dvd_iff.mpr hr
    refine ⟨fun d ↦ ⟨d + 1, fun i hi ↦ ?_⟩, fun d ↦ ⟨d + 1, fun i hi ↦ ?_⟩⟩
    · rw [add_sub_cancel_left]
      exact dvd_mul_of_dvd_right ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) hi).trans
        (pow_dvd_pow_of_dvd hXr i)) c
    · rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right ((pow_dvd_pow (PowerSeries.X : R⟦X⟧) hi).trans
        (pow_dvd_pow_of_dvd hXr i)) c)
  have hpair1 : (∏' n : ℕ, (1 + x * q ^ n)) * (∏' n : ℕ, (1 - x * q ^ n)) =
      ∏' n : ℕ, (1 - x ^ 2 * (q ^ 2) ^ n) := by
    rw [PowerSeries.tprod_mul_tprod (hdvd_pm x q hq).1 (hdvd_pm x q hq).2]
    exact tprod_congr fun n ↦ by rw [show (q ^ 2) ^ n = q ^ n * q ^ n by rw [← mul_pow, sq]]; ring
  have hpair2 : (∏' n : ℕ, (1 + (x * y) * q ^ n)) * (∏' n : ℕ, (1 - (x * y) * q ^ n)) =
      ∏' n : ℕ, (1 - (q * y) * (q ^ 2) ^ n) := by
    rw [PowerSeries.tprod_mul_tprod (hdvd_pm (x * y) q hq).1 (hdvd_pm (x * y) q hq).2]
    exact tprod_congr fun n ↦ by
      dsimp only [q]
      rw [show ((x ^ 2 * y) ^ 2) ^ n = (x ^ 2 * y) ^ n * (x ^ 2 * y) ^ n by rw [← mul_pow, sq]]
      ring
  have heven_odd : ∀ c : R⟦X⟧,
      (∏' n : ℕ, (1 - c * (q ^ 2) ^ n)) * (∏' n : ℕ, (1 - (q * c) * (q ^ 2) ^ n)) =
        ∏' n : ℕ, (1 - c * q ^ n) := fun c ↦ by
    have hsplit := PowerSeries.tprod_eq_prod_range_tprod_mul_add (m := 2) (NeZero.ne 2)
      (g := fun i : ℕ ↦ 1 - c * q ^ i) (hdvd_pm c q hq).2
    rw [Finset.prod_range_succ, Finset.prod_range_one] at hsplit; rw [hsplit]; congr 1
    · exact tprod_congr fun n ↦ by rw [add_zero, pow_mul]
    · exact tprod_congr fun n ↦ by rw [pow_add, pow_one, pow_mul]; ring
  calc ((∏' n : ℕ, (1 - q ^ (n + 1))) * (∏' n : ℕ, (1 + x * q ^ n)) *
          (∏' n : ℕ, (1 + (x * y) * q ^ n)) * (∏' n : ℕ, (1 - (x ^ 4 * y) * (q ^ 2) ^ n)) *
          (∏' n : ℕ, (1 - y * (q ^ 2) ^ n))) *
        ((∏' n : ℕ, (1 - x * q ^ n)) * (∏' n : ℕ, (1 - (x * y) * q ^ n)))
      = (∏' n : ℕ, (1 - q ^ (n + 1))) *
          (((∏' n : ℕ, (1 + x * q ^ n)) * (∏' n : ℕ, (1 - x * q ^ n))) *
            (∏' n : ℕ, (1 - (q * x ^ 2) * (q ^ 2) ^ n))) *
          ((∏' n : ℕ, (1 - y * (q ^ 2) ^ n)) *
            ((∏' n : ℕ, (1 + (x * y) * q ^ n)) * (∏' n : ℕ, (1 - (x * y) * q ^ n)))) := by
          rw [show q * x ^ 2 = x ^ 4 * y by dsimp only [q]; ring]; ring
    _ = _ := by rw [hpair1, hpair2, heven_odd (x ^ 2), heven_odd y]

private lemma coeff_prod_eq_coeff_prod_of_dvd {R : Type*} [CommRing R] {s₁ s₂ : Finset ℕ}
    (hs : s₁ ⊆ s₂) {g : ℕ → R⟦X⟧} {n : ℕ}
    (hg : ∀ i ∈ s₂ \ s₁, PowerSeries.X ^ (n + 1) ∣ g i - 1) :
    PowerSeries.coeff n (∏ i ∈ s₂, g i) = PowerSeries.coeff n (∏ i ∈ s₁, g i) := by
  have hs' : s₂ = s₁ ∪ (s₂ \ s₁) := (Finset.union_sdiff_of_subset hs).symm
  rw [hs', Finset.prod_union disjoint_sdiff_self_right]
  have h1 : PowerSeries.X ^ (n + 1) ∣ (∏ i ∈ s₂ \ s₁, g i) - 1 := by
    have key : ∀ t : Finset ℕ, (∀ i ∈ t, PowerSeries.X ^ (n + 1) ∣ g i - 1) →
        PowerSeries.X ^ (n + 1) ∣ (∏ i ∈ t, g i) - 1 := fun t ↦ by
      induction t using Finset.cons_induction with
      | empty => intro _; simp
      | cons a t' ha ih =>
        intro ht
        rw [Finset.prod_cons, show g a * (∏ i ∈ t', g i) - 1 =
          (g a - 1) * (∏ i ∈ t', g i) + ((∏ i ∈ t', g i) - 1) by ring]
        exact dvd_add (dvd_mul_of_dvd_left (ht a (Finset.mem_cons_self a t')) _)
          (ih fun i hi ↦ ht i (Finset.mem_cons_of_mem hi))
    exact key (s₂ \ s₁) hg
  have hsub : PowerSeries.X ^ (n + 1) ∣
      (∏ i ∈ s₁, g i) * (∏ i ∈ s₂ \ s₁, g i) - ∏ i ∈ s₁, g i := by
    rw [show (∏ i ∈ s₁, g i) * (∏ i ∈ s₂ \ s₁, g i) - ∏ i ∈ s₁, g i =
      (∏ i ∈ s₁, g i) * ((∏ i ∈ s₂ \ s₁, g i) - 1) by ring]
    exact dvd_mul_of_dvd_right h1 _
  exact coeff_eq_of_X_pow_dvd_sub hsub

private lemma X_pow_dvd_tprod_sub_prod_range {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {g : ℕ → R⟦X⟧} (hg : ∀ d i, d + 1 ≤ i → PowerSeries.X ^ (d + 1) ∣ g i - 1)
    (m : ℕ) :
    PowerSeries.X ^ (m + 1) ∣ (∏' n : ℕ, g n) - ∏ n ∈ Finset.range (m + 1), g n := by
  have hp := PowerSeries.WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (fun n ↦ Finset.range (n + 1)) fun n i hi ↦
      hg n i (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  rw [PowerSeries.X_pow_dvd_iff]; intro d hd
  rw [map_sub, hp.tprod_eq, PowerSeries.coeff_mk, sub_eq_zero]
  have h1 := coeff_prod_eq_coeff_prod_of_dvd (Finset.range_mono (le_max_left (d + 1) (m + 1)))
    (g := g) (n := d) fun i hi ↦
      hg d i (Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2))
  have h2 := coeff_prod_eq_coeff_prod_of_dvd (Finset.range_mono (le_max_right (d + 1) (m + 1)))
    (g := g) (n := d) fun i hi ↦
      (pow_dvd_pow (PowerSeries.X : R⟦X⟧) (Nat.succ_le_succ (Nat.lt_succ_iff.mp hd))).trans
        (hg m i (Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hi).2)))
  exact h1.symm.trans h2

private lemma laurent_quintuple_product_tprod :
    let : TopologicalSpace (LaurentPolynomial ℤ) := ⊥
    let z : LaurentPolynomial ℤ := LaurentPolynomial.T 1
    let z_inv : LaurentPolynomial ℤ := LaurentPolynomial.T (-1)
    (∏' n : ℕ, (1 - (PowerSeries.X : (LaurentPolynomial ℤ)⟦X⟧) ^ (n + 1))) *
        (∏' n : ℕ, (1 - PowerSeries.C z * PowerSeries.X ^ n)) *
        (∏' n : ℕ, (1 - PowerSeries.C z_inv * PowerSeries.X ^ (n + 1))) *
        (∏' n : ℕ, (1 - PowerSeries.C (z ^ 2) * PowerSeries.X ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 - PowerSeries.C (z_inv ^ 2) * PowerSeries.X ^ (2 * n + 1))) =
      ∑' k : ℤ, PowerSeries.C (LaurentPolynomial.T (3 * k) - LaurentPolynomial.T (1 - 3 * k)) *
        (PowerSeries.X : (LaurentPolynomial ℤ)⟦X⟧) ^ pentagonal k := by
  intro _ z z_inv
  have : DiscreteTopology (LaurentPolynomial ℤ) := ⟨rfl⟩
  set u : (LaurentPolynomial ℤ)⟦X⟧ := PowerSeries.C z
  set d : (LaurentPolynomial ℤ)⟦X⟧ := PowerSeries.C (LaurentPolynomial.T (-2)) * PowerSeries.X
  have h := tprod_quintuple_product (u := u) (d := d) (Or.inr (by simp [d]))
  have hu2d : u ^ 2 * d = PowerSeries.X := by
    dsimp only [u, d, z]
    rw [← mul_assoc, ← map_pow, ← map_mul, LaurentPolynomial.T_pow,
      show (2 : ℕ) * (1 : ℤ) = 2 by decide, ← LaurentPolynomial.T_add,
      show (2 : ℤ) + (-2) = 0 by decide, LaurentPolynomial.T_zero, map_one, one_mul]
  have hud : u * d = PowerSeries.C z_inv * PowerSeries.X := by
    dsimp only [u, d, z, z_inv]
    rw [← mul_assoc, ← map_mul, ← LaurentPolynomial.T_add, show (1 : ℤ) + (-2) = -1 by decide]
  have hu4d : u ^ 4 * d = PowerSeries.C (z ^ 2) * PowerSeries.X := by
    dsimp only [u, d, z]
    rw [← mul_assoc, ← map_pow, ← map_mul, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow,
      ← LaurentPolynomial.T_add]; congr 2
  have hd_eq : d = PowerSeries.C (z_inv ^ 2) * PowerSeries.X := by
    dsimp only [d, z_inv]; rw [LaurentPolynomial.T_pow]; congr 2
  dsimp only at h; rw [hu2d, hud, hu4d] at h
  rw [show (∏' n : ℕ, (1 - (PowerSeries.C z_inv * PowerSeries.X) * PowerSeries.X ^ n)) =
      ∏' n : ℕ, (1 - PowerSeries.C z_inv * PowerSeries.X ^ (n + 1)) from
      tprod_congr fun _ ↦ by rw [mul_assoc, ← pow_succ'],
    show (∏' n : ℕ, (1 - (PowerSeries.C (z ^ 2) * PowerSeries.X) * (PowerSeries.X ^ 2) ^ n)) =
      ∏' n : ℕ, (1 - PowerSeries.C (z ^ 2) * PowerSeries.X ^ (2 * n + 1)) from
      tprod_congr fun _ ↦ by rw [← pow_mul, mul_assoc, ← pow_succ'],
    show (∏' n : ℕ, (1 - d * (PowerSeries.X ^ 2) ^ n)) =
      ∏' n : ℕ, (1 - PowerSeries.C (z_inv ^ 2) * PowerSeries.X ^ (2 * n + 1)) from
      tprod_congr fun _ ↦ by rw [hd_eq, ← pow_mul, mul_assoc, ← pow_succ']] at h
  rw [h]; refine tsum_congr fun k ↦ ?_
  dsimp only [u, d, z]
  rw [mul_pow, ← map_pow, ← map_pow, ← map_pow, ← map_sub, LaurentPolynomial.T_pow,
    LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, mul_one, mul_one, ← mul_assoc, ← map_mul,
    sub_mul, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
  have hp := two_mul_natCast_pentagonal k
  have h1 : (↑(3 * k ^ 2 + 2 * k).toNat : ℤ) + ↑(pentagonal k) * -2 = 3 * k := by
    rw [Int.toNat_of_nonneg (three_sq_add_two_nonneg k)]; linarith
  have h2 : (↑(3 * k ^ 2 - 4 * k + 1).toNat : ℤ) + ↑(pentagonal k) * -2 = 1 - 3 * k := by
    rw [Int.toNat_of_nonneg (three_sq_sub_four_add_one_nonneg k)]; linarith
  rw [h1, h2]

/-- **Unscaled Bivariate Formal Quintuple Product Identity** in `(LaurentPolynomial ℤ)⟦X⟧`,
at degree `m`: for $z = T(1)$ and $z^{-1} = T(-1)$, the `X ^ m` coefficient of
$(X; X)_\infty (z; X)_\infty (z^{-1} X; X)_\infty (z^2 X; X^2)_\infty (z^{-2} X; X^2)_\infty$
equals $\sum_{k \in \mathbb{Z},\, k(3k-1)/2 = m} (z^{3k} - z^{1 - 3k})$. -/
theorem laurent_quintuple_product (m : ℕ) :
    let z : LaurentPolynomial ℤ := LaurentPolynomial.T 1
    let z_inv : LaurentPolynomial ℤ := LaurentPolynomial.T (-1)
    PowerSeries.coeff m
        ((∏ n ∈ Finset.range (m + 1),
            (1 - (PowerSeries.X : (LaurentPolynomial ℤ)⟦X⟧) ^ (n + 1))) *
          (∏ n ∈ Finset.range (m + 1), (1 - PowerSeries.C z * PowerSeries.X ^ n)) *
          (∏ n ∈ Finset.range (m + 1),
            (1 - PowerSeries.C z_inv * PowerSeries.X ^ (n + 1))) *
          (∏ n ∈ Finset.range (m + 1),
            (1 - PowerSeries.C (z ^ 2) * PowerSeries.X ^ (2 * n + 1))) *
          (∏ n ∈ Finset.range (m + 1),
            (1 - PowerSeries.C (z_inv ^ 2) * PowerSeries.X ^ (2 * n + 1)))) =
      ∑ k ∈ Finset.Icc (-(m : ℤ) - 1) (m + 1),
        if pentagonal k = m then LaurentPolynomial.T (3 * k) - LaurentPolynomial.T (1 - 3 * k)
        else 0 := by
  intro z z_inv
  let : TopologicalSpace (LaurentPolynomial ℤ) := ⊥
  have : DiscreteTopology (LaurentPolynomial ℤ) := ⟨rfl⟩
  have hid := laurent_quintuple_product_tprod
  dsimp only at hid
  have hdvd_mul : ∀ {A A' B B' : (LaurentPolynomial ℤ)⟦X⟧},
      PowerSeries.X ^ (m + 1) ∣ A - A' → PowerSeries.X ^ (m + 1) ∣ B - B' →
      PowerSeries.X ^ (m + 1) ∣ A * B - A' * B' := fun {A A' B B'} hA hB ↦ by
    rw [show A * B - A' * B' = (A - A') * B + A' * (B - B') by ring]
    exact dvd_add (dvd_mul_of_dvd_left hA _) (dvd_mul_of_dvd_right hB _)
  have h1 := X_pow_dvd_tprod_sub_prod_range (R := LaurentPolynomial ℤ)
    (g := fun n : ℕ ↦ 1 - PowerSeries.X ^ (n + 1)) (fun d i hi ↦ by
      rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow _ (by omega))) m
  have h2 := X_pow_dvd_tprod_sub_prod_range (R := LaurentPolynomial ℤ)
    (g := fun n : ℕ ↦ 1 - PowerSeries.C z * PowerSeries.X ^ n) (fun d i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ hi) _)) m
  have h3 := X_pow_dvd_tprod_sub_prod_range (R := LaurentPolynomial ℤ)
    (g := fun n : ℕ ↦ 1 - PowerSeries.C z_inv * PowerSeries.X ^ (n + 1)) (fun d i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)) m
  have h4 := X_pow_dvd_tprod_sub_prod_range (R := LaurentPolynomial ℤ)
    (g := fun n : ℕ ↦ 1 - PowerSeries.C (z ^ 2) * PowerSeries.X ^ (2 * n + 1)) (fun d i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)) m
  have h5 := X_pow_dvd_tprod_sub_prod_range (R := LaurentPolynomial ℤ)
    (g := fun n : ℕ ↦ 1 - PowerSeries.C (z_inv ^ 2) * PowerSeries.X ^ (2 * n + 1))
    (fun d i hi ↦ by
      rw [sub_sub_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)) m
  have hL := coeff_eq_of_X_pow_dvd_sub
    (hdvd_mul (hdvd_mul (hdvd_mul (hdvd_mul h1 h2) h3) h4) h5)
  let hterm : ℤ → (LaurentPolynomial ℤ)⟦X⟧ := fun k ↦
    PowerSeries.C (LaurentPolynomial.T (3 * k) - LaurentPolynomial.T (1 - 3 * k)) *
      (PowerSeries.X : (LaurentPolynomial ℤ)⟦X⟧) ^ pentagonal k
  have hterm_dvd : ∀ D : ℕ, ∃ s : Finset ℤ, ∀ k, k ∉ s → PowerSeries.X ^ (D + 1) ∣ hterm k :=
    fun D ↦ ⟨Finset.Icc (-(D : ℤ) - 1) (D + 1), fun k hk ↦ by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
      have hp := two_mul_natCast_pentagonal k
      have hge : D + 1 ≤ pentagonal k := by
        rcases hk with h | h
        · have hk' : k ≤ -(D : ℤ) - 2 := by omega
          have : 2 * (D + 1 : ℤ) ≤ 2 * (pentagonal k : ℤ) := by nlinarith
          omega
        · have hk' : (D : ℤ) + 2 ≤ k := by omega
          have : 2 * (D + 1 : ℤ) ≤ 2 * (pentagonal k : ℤ) := by nlinarith
          omega
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ hge) _⟩
  have hsum := (hasSum_of_X_pow_dvd_compl hterm_dvd).summable.hasSum
  have hR' : PowerSeries.coeff m (∑' k : ℤ, hterm k) =
      PowerSeries.coeff m (∑ k ∈ Finset.Icc (-(m : ℤ) - 1) (m + 1), hterm k) := by
    have hsub := coeff_eq_sum_of_hasSum_X_pow_dvd hsum
        (s := Finset.Icc (-(m : ℤ) - 1) (m + 1)) fun k hk ↦ by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
      have hp := two_mul_natCast_pentagonal k
      have hge : m + 1 ≤ pentagonal k := by
        rcases hk with h | h
        · have hk' : k ≤ -(m : ℤ) - 2 := by omega
          have : 2 * ((m : ℤ) + 1) ≤ 2 * (pentagonal k : ℤ) := by
            rw [hp]; nlinarith
          omega
        · have hk' : (m : ℤ) + 2 ≤ k := by omega
          have : 2 * ((m : ℤ) + 1) ≤ 2 * (pentagonal k : ℤ) := by
            rw [hp]; nlinarith
          omega
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ hge) _
    exact coeff_eq_of_X_pow_dvd_sub hsub
  rw [← hL, hid, hR', map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [hterm]
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hkm : pentagonal k = m
  · simp [hkm]
  · simp [hkm, Ne.symm hkm]

end FormalQuintupleProduct

end Papers.arxiv_2505_19991
