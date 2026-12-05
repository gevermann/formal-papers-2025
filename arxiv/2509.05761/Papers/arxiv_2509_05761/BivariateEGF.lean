module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Spivey-type
   recurrence relation for fully degenerate Bell polynomials", arXiv:2509.05761v1,
   https://arxiv.org/abs/2509.05761v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05761.Definitions

import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Bivariate Exponential Generating Functions and Factorizations

Formal iterated-derivative shift identity, bivariate coefficient extraction lemmas, and bivariate
exponential generating-function factorizations (Kim--Kim Eq. (2) and Eqs. (15)--(20)) in
`MvPowerSeries (Fin 2) R` for Section 2 of Taekyun Kim and Dae San Kim,
*Spivey-type recurrence relation for fully degenerate Bell polynomials* (`arXiv:2509.05761v1`).

## Main declarations

- `Papers.arxiv_2509_05761.PowerSeries.iterate_derivative_egf`: $m$-fold formal derivative
  shift on exponential generating series.
- `Papers.arxiv_2509_05761.fin2_coeff_eq_choose_mul`,
  `Papers.arxiv_2509_05761.fin2_coeff_subst_sum_all`,
  `Papers.arxiv_2509_05761.cancel_inv_factorial_mul`: bivariate coefficient extraction and
  factorial-denominator cancellation lemmas in `MvPowerSeries (Fin 2) R`.
- `Papers.arxiv_2509_05761.MvPowerSeries.bivariate_egf_degenerateBellPoly`,
  `Papers.arxiv_2509_05761.MvPowerSeries.bivariate_egf_fullyDegenerateBellPoly`,
  `Papers.arxiv_2509_05761.MvPowerSeries.bivariate_egf_fullyDegenerateBellNum`,
  `Papers.arxiv_2509_05761.MvPowerSeries.bivariate_egf_degenerateFubiniPoly`: bivariate EGF
  factorizations for $\phi_{n+m,\lambda}(x)$, $\mathrm{Bel}_{n+m,\lambda}(x)$,
  $\mathrm{Bel}_{n+m,\lambda}$, and $F_{n+m,\lambda}(t)$.
-/

public section

namespace Papers.arxiv_2509_05761

open Finset
open scoped PowerSeries

/-! ### Formal iterated derivative shift on exponential generating series -/

namespace PowerSeries

/-- Iterated formal derivative of an exponential generating series shifts coefficients by `m`:
$\left(\frac{d}{dX}\right)^m \sum_{k=0}^\infty a_k \frac{X^k}{k!} =
\sum_{n=0}^\infty a_{n+m} \frac{X^n}{n!}$. -/
theorem iterate_derivative_egf {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℕ → R) (m : ℕ) :
    (PowerSeries.derivative^[m])
        (PowerSeries.mk fun k ↦ algebraMap ℚ R (1 / (k.factorial : ℚ)) * a k) =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * a (n + m) := by
  ext n
  rw [PowerSeries.coeff_iterate_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    ← Nat.add_descFactorial_eq_ascFactorial, Nat.descFactorial_eq_div (Nat.le_add_left m n),
    Nat.add_sub_cancel]
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hnm0 : ((n + m).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + m))
  rw [← mul_assoc, ← map_natCast (algebraMap ℚ R),
    Nat.cast_div (Nat.factorial_dvd_factorial (Nat.le_add_right n m)) hn0, ← map_mul,
    show ((n + m).factorial : ℚ) / (n.factorial : ℚ) * (1 / ((n + m).factorial : ℚ)) =
      1 / (n.factorial : ℚ) by field_simp [hn0, hnm0]]

end PowerSeries

/-! ### Bivariate shift operator and coefficient extraction in `MvPowerSeries (Fin 2) R` -/

section BivariateShift

private lemma inv_factorial_mul_inv_factorial {R : Type*} [CommRing R] [Algebra ℚ R]
    {l n : ℕ} (hln : l ≤ n) :
    algebraMap ℚ R (1 / (l.factorial : ℚ)) * algebraMap ℚ R (1 / ((n - l).factorial : ℚ)) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.choose l : R) := by
  have hl0 : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hnl0 : ((n - l).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - l))
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hch : (n.choose l : ℚ) * (l.factorial : ℚ) * ((n - l).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hln
  rw [← map_natCast (algebraMap ℚ R) (n.choose l), ← map_mul, ← map_mul]
  congr 1; field_simp [hl0, hnl0, hn0]; linarith

/-- Bivariate coefficient extraction for `f.subst (X 0 + X 1)` applied to an exponential
generating series in `MvPowerSeries (Fin 2) R`. -/
theorem fin2_coeff_eq_choose_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (a : ℕ → R) (n m : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 m)
        ((PowerSeries.mk fun k ↦ algebraMap ℚ R (1 / (k.factorial : ℚ)) * a k).subst
          ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) + MvPowerSeries.X 1)) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) *
        algebraMap ℚ R (1 / (m.factorial : ℚ)) * a (n + m) := by
  let e : Fin 2 →₀ ℕ := Finsupp.single 0 n + Finsupp.single 1 m
  have he0 : e 0 = n := by simp [e]
  have he1 : e 1 = m := by simp [e]
  change MvPowerSeries.coeff e _ = _
  rw [PowerSeries.coeff_subst_X_zero_add_X_one, PowerSeries.coeff_mk, he0, he1]
  have hq := inv_factorial_mul_inv_factorial (R := R) (Nat.le_add_right n m)
  rw [Nat.add_sub_cancel_left] at hq
  rw [← mul_assoc, mul_comm ((n + m).choose n : R), ← hq]

private lemma coeff_subst_X_single_zero {R : Type*} [CommRing R] (f : R⟦X⟧) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d
        (f.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R)) =
      if d 1 = 0 then PowerSeries.coeff (d 0) f else 0 := by
  rw [PowerSeries.coeff_subst_single]
  have hiff : d = Finsupp.single 0 (d 0) ↔ d 1 = 0 := by
    refine ⟨fun h ↦ by rw [h]; simp, fun h ↦ ?_⟩
    ext i; fin_cases i <;> simp [h]
  simp only [hiff]

private lemma degExp_pow {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R) (m : ℕ) :
    (PowerSeries.degExp lam x) ^ m = PowerSeries.degExp lam ((m : R) * x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, ← PowerSeries.degExp_add, Nat.cast_add_one, add_mul, one_mul]

private lemma coeff_subst_X_one_mul_degExp_neg_single {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (g : R⟦X⟧) (k j : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 j + Finsupp.single 1 k)
        (g.subst ((MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R) *
          (PowerSeries.degExp lam (-lam)).subst (MvPowerSeries.X 0))) =
      PowerSeries.coeff k g *
        (algebraMap ℚ R (1 / (j.factorial : ℚ)) *
          degenerateDescFactorial lam (-((k : R) * lam)) j) := by
  let X₀ : MvPowerSeries (Fin 2) R := MvPowerSeries.X 0
  let X₁ : MvPowerSeries (Fin 2) R := MvPowerSeries.X 1
  let u₀ : MvPowerSeries (Fin 2) R := (PowerSeries.degExp lam (-lam)).subst X₀
  let e : Fin 2 →₀ ℕ := Finsupp.single 0 j + Finsupp.single 1 k
  have hu : PowerSeries.HasSubst (X₁ * u₀) := (PowerSeries.HasSubst.X 1).mul_left
  have hu_pow : ∀ m : ℕ, (X₁ * u₀) ^ m =
      X₁ ^ m * ((PowerSeries.degExp lam (-((m : R) * lam))).subst X₀) := fun m ↦ by
    rw [mul_pow, ← PowerSeries.subst_pow (PowerSeries.HasSubst.X 0), degExp_pow, mul_neg]
  have hcoeff_pow : ∀ m : ℕ, MvPowerSeries.coeff e ((X₁ * u₀) ^ m) =
      if m = k then
        algebraMap ℚ R (1 / (j.factorial : ℚ)) *
          degenerateDescFactorial lam (-((k : R) * lam)) j
      else 0 := fun m ↦ by
    rw [hu_pow m, MvPowerSeries.X_pow_eq (1 : Fin 2) m, MvPowerSeries.coeff_monomial_mul]
    by_cases hmk : m = k
    · subst hmk
      have hle : Finsupp.single (1 : Fin 2) m ≤ e := fun i ↦ by fin_cases i <;> simp [e]
      have hsub : e - Finsupp.single 1 m = Finsupp.single 0 j := by ext i; fin_cases i <;> simp [e]
      rw [ite_eq_left hle, one_mul, hsub, coeff_subst_X_single_zero, ite_eq_left rfl]
      simp [PowerSeries.coeff_degExp, Algebra.smul_def, one_div]
    · rw [ite_eq_right hmk]
      split_ifs with hle
      · have hle1 : m ≤ k := by simpa [e] using hle 1
        have hsub1 : (e - Finsupp.single (1 : Fin 2) m) 1 = k - m := by simp [e]
        rw [one_mul, coeff_subst_X_single_zero, ite_eq_right (by omega)]
      · rfl
  change MvPowerSeries.coeff e (g.subst (X₁ * u₀)) = _
  rw [PowerSeries.coeff_subst hu, finsum_eq_single _ k]
  · rw [smul_eq_mul, hcoeff_pow k, ite_eq_left rfl]
  · intro m hm
    rw [hcoeff_pow m, ite_eq_right hm, smul_zero]

private lemma coeff_subst_X_zero_mul_subst_shift {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (f g : R⟦X⟧) (n m : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 m)
        (f.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) *
          g.subst ((MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R) *
            (PowerSeries.degExp lam (-lam)).subst (MvPowerSeries.X 0))) =
      PowerSeries.coeff m g *
        PowerSeries.coeff n (f * PowerSeries.degExp lam (-((m : R) * lam))) := by
  let e : Fin 2 →₀ ℕ := Finsupp.single 0 n + Finsupp.single 1 m
  let S : Finset ((Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)) :=
    (Finset.range (n + 1)).image fun l ↦
      (Finsupp.single 0 l, Finsupp.single 0 (n - l) + Finsupp.single 1 m)
  have hS_sub : S ⊆ Finset.antidiagonal e := by
    intro p hp
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hp
    have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [Finset.mem_antidiagonal]
    ext i; fin_cases i <;> simp [e, hln]
  have hS_zero : ∀ p ∈ Finset.antidiagonal e, p ∉ S →
      MvPowerSeries.coeff p.1
          (f.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R)) *
        MvPowerSeries.coeff p.2
          (g.subst ((MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R) *
            (PowerSeries.degExp lam (-lam)).subst (MvPowerSeries.X 0))) = 0 := by
    intro p hp hpS
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp1 : p.1 1 = 0
    · exfalso; apply hpS
      have h0 : p.1 0 + p.2 0 = n := by simpa [e] using DFunLike.congr_fun hp 0
      have h1 : p.2 1 = m := by simpa [e, hp1] using DFunLike.congr_fun hp 1
      refine Finset.mem_image.mpr ⟨p.1 0, Finset.mem_range.mpr (by omega), Prod.ext ?_ ?_⟩
      · ext i; fin_cases i <;> simp [hp1]
      · ext i; fin_cases i
        · simp [show p.2 0 = n - p.1 0 by omega]
        · simp [h1]
    · rw [coeff_subst_X_single_zero, ite_eq_right hp1, zero_mul]
  change MvPowerSeries.coeff e _ = _
  rw [MvPowerSeries.coeff_mul, ← Finset.sum_subset hS_sub hS_zero, Finset.sum_image,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [coeff_subst_X_single_zero, ite_eq_left (by simp), Finsupp.single_eq_same,
      coeff_subst_X_one_mul_degExp_neg_single, PowerSeries.coeff_degExp, Algebra.smul_def, one_div]
    ring
  · intro l₁ _ l₂ _ heq
    simpa using DFunLike.congr_fun (congrArg Prod.fst heq) 0

private lemma fin2_coeff_subst_sum_conv {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (a : ℕ → R) (c : ℕ → R) (u : ℕ → R⟦X⟧) (b : ℕ → ℕ → R) (n m : ℕ)
    (hu : ∀ k : ℕ,
      u k * PowerSeries.degExp lam (-((m : R) * lam)) =
        PowerSeries.mk fun j ↦ algebraMap ℚ R (1 / (j.factorial : ℚ)) * b k j) :
    MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 m)
        (∑ k ∈ Finset.range (m + 1),
          MvPowerSeries.C (c k) *
            (((PowerSeries.mk fun l ↦ algebraMap ℚ R (1 / (l.factorial : ℚ)) * a l) *
              u k).subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R)) *
            ((PowerSeries.degExp lam 1 - 1) ^ k).subst
              ((MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R) *
                (PowerSeries.degExp lam (-lam)).subst (MvPowerSeries.X 0))) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * algebraMap ℚ R (1 / (m.factorial : ℚ)) *
        ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
          c k * (k.factorial : R) * degenerateStirlingSecond lam m k * (n.choose l : R) *
            b k (n - l) * a l := by
  let A₀ : R⟦X⟧ := PowerSeries.mk fun l ↦ algebraMap ℚ R (1 / (l.factorial : ℚ)) * a l
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, MvPowerSeries.coeff_C_mul, coeff_subst_X_zero_mul_subst_shift]
  have hdeg_pow : PowerSeries.coeff m ((PowerSeries.degExp lam 1 - 1) ^ k) =
      (k.factorial : R) * (algebraMap ℚ R (1 / (m.factorial : ℚ)) *
        degenerateStirlingSecond lam m k) := by
    rw [PowerSeries.degExp_one_sub_one_pow, PowerSeries.coeff_smul,
      PowerSeries.coeff_degStirlingSecondPow, smul_eq_mul]
  have hconv : PowerSeries.coeff n (A₀ * u k * PowerSeries.degExp lam (-((m : R) * lam))) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) *
        ∑ l ∈ Finset.range (n + 1), (n.choose l : R) * b k (n - l) * a l := by
    rw [mul_assoc, hu k, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    simp only [A₀, PowerSeries.coeff_mk]
    rw [mul_mul_mul_comm, inv_factorial_mul_inv_factorial hln]
    ring
  rw [hdeg_pow, hconv]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma coeff_mul_subst_degExp_sub_one_pow_eq_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (w : MvPowerSeries (Fin 2) R) {d : Fin 2 →₀ ℕ} {k : ℕ} (hk : d 1 < k) :
    MvPowerSeries.coeff d (w * ((PowerSeries.degExp lam 1 - 1) ^ k).subst
      ((MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R) *
        (PowerSeries.degExp lam (-lam)).subst (MvPowerSeries.X 0))) = 0 := by
  let u₀ : MvPowerSeries (Fin 2) R := (PowerSeries.degExp lam (-lam)).subst (MvPowerSeries.X 0)
  let U : MvPowerSeries (Fin 2) R := MvPowerSeries.X 1 * u₀
  change MvPowerSeries.coeff d (w * ((PowerSeries.degExp lam 1 - 1) ^ k).subst U) = 0
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  have hp2_1 : p.2 1 ≤ d 1 := by
    have h1 := DFunLike.congr_fun hp 1
    rw [Finsupp.add_apply] at h1; omega
  have hp2_zero :
      MvPowerSeries.coeff p.2 (((PowerSeries.degExp lam 1 - 1) ^ k).subst U) = 0 := by
    rw [PowerSeries.coeff_subst ((PowerSeries.HasSubst.X 1).mul_left)]
    refine finsum_eq_zero_of_forall_eq_zero fun j ↦ ?_
    have hpow_deg : PowerSeries.coeff j ((PowerSeries.degExp lam 1 - 1) ^ k) =
        (k.factorial : R) * (algebraMap ℚ R (1 / (j.factorial : ℚ)) *
          degenerateStirlingSecond lam j k) := by
      rw [PowerSeries.degExp_one_sub_one_pow, PowerSeries.coeff_smul,
        PowerSeries.coeff_degStirlingSecondPow, smul_eq_mul]
    by_cases hjk : j < k
    · simp [hpow_deg, degenerateStirlingSecond_eq_zero_of_lt lam hjk]
    · have hsub_coeff : MvPowerSeries.coeff p.2 (U ^ j) = 0 := by
        rw [mul_pow, MvPowerSeries.X_pow_eq (1 : Fin 2) j, MvPowerSeries.coeff_monomial_mul,
          ite_eq_right]
        intro hle
        have hle1 := hle 1; simp at hle1; omega
      rw [hsub_coeff, smul_zero]
  rw [hp2_zero, mul_zero]

private lemma constantCoeff_degExp_one_subst_U_sub_one {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) :
    MvPowerSeries.constantCoeff
      ((PowerSeries.degExp lam 1).subst
        ((MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R) *
          (PowerSeries.degExp lam (-lam)).subst (MvPowerSeries.X 0)) - 1) = 0 := by
  rw [map_sub, PowerSeries.constantCoeff_subst_of_constantCoeff_zero (by simp),
    PowerSeries.constantCoeff_degExp, map_one, MvPowerSeries.constantCoeff_one, sub_self]

private lemma constantCoeff_C_mul_degExp_sub_one_subst_X0 {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam x : R) :
    MvPowerSeries.constantCoeff
      ((PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)).subst
        (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R)) = 0 :=
  PowerSeries.constantCoeff_subst_eq_zero (by simp) _
    (by simp [PowerSeries.constantCoeff_degExp])

private lemma constantCoeff_C_mul_degExp_mul_subst_U_sub_one {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam x : R) :
    MvPowerSeries.constantCoeff
      ((PowerSeries.C x * PowerSeries.degExp lam 1).subst
          (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) *
        ((PowerSeries.degExp lam 1).subst
          ((MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R) *
            (PowerSeries.degExp lam (-lam)).subst (MvPowerSeries.X 0)) - 1)) = 0 := by
  rw [map_mul, constantCoeff_degExp_one_subst_U_sub_one, mul_zero]

/-- General bivariate coefficient extraction for products
`A₀.subst (X 0) * G.subst (w₀.subst (X 0) * ((degExp lam 1).subst U - 1))`. -/
theorem fin2_coeff_subst_sum_all {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (G : R⟦X⟧) (A₀ w₀ : R⟦X⟧) (a : ℕ → R) (b : ℕ → ℕ → R) (n m : ℕ)
    (hA₀ : A₀ = PowerSeries.mk fun l ↦ algebraMap ℚ R (1 / (l.factorial : ℚ)) * a l)
    (hw₀ : ∀ k : ℕ,
      w₀ ^ k * PowerSeries.degExp lam (-((m : R) * lam)) =
        PowerSeries.mk fun j ↦ algebraMap ℚ R (1 / (j.factorial : ℚ)) * b k j) :
    MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 m)
        (A₀.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) *
          G.subst (w₀.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) *
            ((PowerSeries.degExp lam 1).subst
              ((MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R) *
                (PowerSeries.degExp lam (-lam)).subst (MvPowerSeries.X 0)) - 1))) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * algebraMap ℚ R (1 / (m.factorial : ℚ)) *
        ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1),
          PowerSeries.coeff k G * (k.factorial : R) * degenerateStirlingSecond lam m k *
            (n.choose l : R) * b k (n - l) * a l := by
  let X₀ : MvPowerSeries (Fin 2) R := MvPowerSeries.X 0
  let U : MvPowerSeries (Fin 2) R :=
    MvPowerSeries.X 1 * (PowerSeries.degExp lam (-lam)).subst X₀
  let z : MvPowerSeries (Fin 2) R := w₀.subst X₀ * ((PowerSeries.degExp lam 1).subst U - 1)
  let e : Fin 2 →₀ ℕ := Finsupp.single 0 n + Finsupp.single 1 m
  have hX₀ : PowerSeries.HasSubst X₀ := PowerSeries.HasSubst.X 0
  have hU : PowerSeries.HasSubst U := (PowerSeries.HasSubst.X 1).mul_left
  have hU0 : MvPowerSeries.constantCoeff ((PowerSeries.degExp lam 1).subst U - 1) = 0 :=
    constantCoeff_degExp_one_subst_U_sub_one lam
  have hz : PowerSeries.HasSubst z := PowerSeries.HasSubst.of_constantCoeff_zero (by simp [z, hU0])
  have hz_pow : ∀ k : ℕ, z ^ k =
      (w₀ ^ k).subst X₀ * ((PowerSeries.degExp lam 1 - 1) ^ k).subst U := fun k ↦ by
    have hsub_u : (PowerSeries.degExp lam 1).subst U - 1 =
        (PowerSeries.degExp lam 1 - 1).subst U := by
      rw [PowerSeries.subst_sub hU, ← (PowerSeries.C (R := R)).map_one, PowerSeries.subst_C,
        map_one]
    dsimp only [z]; rw [hsub_u, mul_pow, ← PowerSeries.subst_pow hX₀, ← PowerSeries.subst_pow hU]
  have htrunc : ∀ p ∈ Finset.antidiagonal e,
      MvPowerSeries.coeff p.2 (G.subst z) =
        ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff k G * MvPowerSeries.coeff p.2 (z ^ k) := by
    intro p hp; rw [Finset.mem_antidiagonal] at hp
    have hp2_1 : p.2 1 ≤ m := by
      have h1' : p.1 1 + p.2 1 = m := by simpa [e] using DFunLike.congr_fun hp 1
      omega
    rw [PowerSeries.coeff_subst hz, finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_]
    · exact Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul _ _
    · rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_range]; by_contra hmk
      have hzero := coeff_mul_subst_degExp_sub_one_pow_eq_zero lam ((w₀ ^ k).subst X₀)
        (by omega : p.2 1 < k)
      rw [← hz_pow k] at hzero; exact hk (by simp [hzero])
  rw [MvPowerSeries.coeff_mul]
  have h1 : ∑ p ∈ Finset.antidiagonal e,
        MvPowerSeries.coeff p.1 (A₀.subst X₀) * MvPowerSeries.coeff p.2 (G.subst z) =
      ∑ p ∈ Finset.antidiagonal e, ∑ k ∈ Finset.range (m + 1),
        PowerSeries.coeff k G *
          (MvPowerSeries.coeff p.1 (A₀.subst X₀) * MvPowerSeries.coeff p.2 (z ^ k)) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [htrunc p hp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, Finset.sum_comm, ← fin2_coeff_subst_sum_conv lam a (fun k ↦ PowerSeries.coeff k G)
    (fun k ↦ w₀ ^ k) b n m hw₀, map_sum, hA₀]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum, ← MvPowerSeries.coeff_mul, hz_pow k, ← mul_assoc,
    ← PowerSeries.subst_mul hX₀, mul_assoc, MvPowerSeries.coeff_C_mul]

end BivariateShift

/-! ### Bivariate power-series algebra and factorizations (Eqs. (15)--(20)) -/

section BivariateAlgebra

private lemma substAlgHom_powerSeries_subst {R σ τ : Type*} [CommRing R]
    {phi : σ → MvPowerSeries τ R} (hphi : MvPowerSeries.HasSubst phi)
    {w : MvPowerSeries σ R} (hw : PowerSeries.HasSubst w) (f : R⟦X⟧) :
    MvPowerSeries.substAlgHom hphi (f.subst w) = f.subst (MvPowerSeries.substAlgHom hphi w) := by
  rw [MvPowerSeries.substAlgHom_apply, PowerSeries.subst_def,
    MvPowerSeries.subst_comp_subst_apply hw.const hphi, PowerSeries.subst_def]
  congr 1; funext _; exact (MvPowerSeries.substAlgHom_apply hphi w).symm

private lemma degExp_subst_add_zero {R τ : Type*} [CommRing R] [Algebra ℚ R] (lam t : R)
    {a b : MvPowerSeries τ R} (ha0 : MvPowerSeries.constantCoeff a = 0)
    (hb0 : MvPowerSeries.constantCoeff b = 0) :
    (PowerSeries.degExp lam t).subst (a + b) =
      (PowerSeries.degExp lam t).subst a *
        (PowerSeries.degExp lam t).subst (b * (PowerSeries.degExp lam (-lam)).subst a) := by
  let phi : Fin 2 → MvPowerSeries τ R := fun i ↦ if i = 0 then a else b
  have hphi : MvPowerSeries.HasSubst phi :=
    MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun i ↦ by
      fin_cases i <;> simp [phi, ha0, hb0]
  have happly := congrArg (MvPowerSeries.substAlgHom hphi)
    (_root_.MvPowerSeries.degExp_subst_add lam t)
  have hX₀ : PowerSeries.HasSubst
      (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) := PowerSeries.HasSubst.X 0
  have hXu : PowerSeries.HasSubst
      ((MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R) *
        (PowerSeries.degExp lam (-lam)).subst (MvPowerSeries.X 0)) :=
    (PowerSeries.HasSubst.X 1).mul_left
  rw [map_mul, substAlgHom_powerSeries_subst hphi (hX₀.add (PowerSeries.HasSubst.X 1)),
    substAlgHom_powerSeries_subst hphi hX₀, substAlgHom_powerSeries_subst hphi hXu,
    map_add, map_mul, substAlgHom_powerSeries_subst hphi hX₀] at happly
  simpa only [MvPowerSeries.substAlgHom_X, phi, ↓reduceIte,
    show (1 : Fin 2) ≠ 0 by decide] using happly

private lemma invOneSubPow_one_subst_mul_eq_one {R τ : Type*} [CommRing R]
    {w : MvPowerSeries τ R} (hw0 : MvPowerSeries.constantCoeff w = 0) :
    (1 - w) * (PowerSeries.invOneSubPow R 1).val.subst w = 1 := by
  have hw : PowerSeries.HasSubst w := PowerSeries.HasSubst.of_constantCoeff_zero hw0
  have h := congrArg (PowerSeries.subst w) ((PowerSeries.invOneSubPow R 1).inv_val)
  rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one, PowerSeries.subst_mul hw,
    PowerSeries.subst_sub hw, ← (PowerSeries.C (R := R)).map_one, PowerSeries.subst_C, map_one,
    PowerSeries.subst_X hw] at h

private lemma invOneSubPow_one_subst_add_zero {R τ : Type*} [CommRing R]
    {a b : MvPowerSeries τ R} (ha0 : MvPowerSeries.constantCoeff a = 0)
    (hb0 : MvPowerSeries.constantCoeff b = 0) :
    (PowerSeries.invOneSubPow R 1).val.subst (a + b) =
      (PowerSeries.invOneSubPow R 1).val.subst a *
        (PowerSeries.invOneSubPow R 1).val.subst
          (b * (PowerSeries.invOneSubPow R 1).val.subst a) := by
  let I : MvPowerSeries τ R → MvPowerSeries τ R := fun w ↦
    (PowerSeries.invOneSubPow R 1).val.subst w
  have h1 : (1 - (a + b)) * I (a + b) = 1 :=
    invOneSubPow_one_subst_mul_eq_one (by simp [ha0, hb0])
  have h2 : (1 - a) * I a = 1 := invOneSubPow_one_subst_mul_eq_one ha0
  have h3 : (1 - b * I a) * I (b * I a) = 1 :=
    invOneSubPow_one_subst_mul_eq_one (by simp [hb0])
  calc I (a + b)
      = I (a + b) * ((1 - b * I a) * I (b * I a)) := by rw [h3, mul_one]
    _ = I (a + b) * ((((1 - a) * I a) - b * I a) * I (b * I a)) := by rw [h2]
    _ = (I (a + b) * (1 - (a + b))) * (I a * I (b * I a)) := by ring
    _ = I a * I (b * I a) := by rw [mul_comm (I (a + b)), h1, one_mul]

private lemma degExp_subst_neg_lam_comp {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R) :
    (PowerSeries.degExp lam (-lam)).subst
        (PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)) =
      (PowerSeries.invOneSubPow R 1).val.subst
        (PowerSeries.C (-lam * x) * (PowerSeries.degExp lam 1 - 1)) := by
  let u₁ : R⟦X⟧ := PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)
  let u₂ : R⟦X⟧ := PowerSeries.C (-lam * x) * (PowerSeries.degExp lam 1 - 1)
  have hu₁ : PowerSeries.HasSubst u₁ := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [u₁])
  have h1 : (1 + PowerSeries.C lam * u₁) * (PowerSeries.degExp lam (-lam)).subst u₁ = 1 := by
    have h := congrArg (PowerSeries.subst u₁)
      (_root_.PowerSeries.one_add_C_mul_X_mul_degExp_neg (R := R) lam)
    rwa [PowerSeries.subst_mul hu₁, PowerSeries.subst_add hu₁, PowerSeries.subst_mul hu₁,
      ← (PowerSeries.C (R := R)).map_one, PowerSeries.subst_C, PowerSeries.subst_C, map_one,
      PowerSeries.subst_X hu₁] at h
  have hu₂0 : PowerSeries.constantCoeff u₂ = 0 := by simp [u₂]
  have h2 : (1 - u₂) * (PowerSeries.invOneSubPow R 1).val.subst u₂ = 1 :=
    invOneSubPow_one_subst_mul_eq_one hu₂0
  have h12 : 1 - u₂ = 1 + PowerSeries.C lam * u₁ := by
    dsimp only [u₁, u₂]; rw [neg_mul, map_neg, ← mul_assoc, ← map_mul]; ring
  rw [h12] at h2
  calc (PowerSeries.degExp lam (-lam)).subst u₁
      = (PowerSeries.degExp lam (-lam)).subst u₁ *
          ((1 + PowerSeries.C lam * u₁) * (PowerSeries.invOneSubPow R 1).val.subst u₂) := by
          rw [h2, mul_one]
    _ = ((1 + PowerSeries.C lam * u₁) * (PowerSeries.degExp lam (-lam)).subst u₁) *
          (PowerSeries.invOneSubPow R 1).val.subst u₂ := by ring
    _ = (PowerSeries.invOneSubPow R 1).val.subst u₂ := by rw [h1, one_mul]

private lemma arg_degExp_subst_add {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R) :
    (PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)).subst
        ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) + MvPowerSeries.X 1) =
      (PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)).subst (MvPowerSeries.X 0) +
        (PowerSeries.C x * PowerSeries.degExp lam 1).subst (MvPowerSeries.X 0) *
          ((PowerSeries.degExp lam 1).subst
            ((MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R) *
              (PowerSeries.degExp lam (-lam)).subst (MvPowerSeries.X 0)) - 1) := by
  have hX₀ : PowerSeries.HasSubst
      (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) := PowerSeries.HasSubst.X 0
  have hX₀₁ := hX₀.add (PowerSeries.HasSubst.X 1)
  rw [PowerSeries.subst_mul hX₀₁, PowerSeries.subst_sub hX₀₁, PowerSeries.subst_C,
    ← (PowerSeries.C (R := R)).map_one, PowerSeries.subst_C, map_one,
    _root_.MvPowerSeries.degExp_subst_add lam 1, PowerSeries.subst_mul hX₀,
    PowerSeries.subst_sub hX₀, PowerSeries.subst_C, PowerSeries.subst_C, map_one,
    PowerSeries.subst_mul hX₀, PowerSeries.subst_C]
  ring

/-- Cancellation of `(n! * m!)⁻¹` factors in commutative `ℚ`-algebras. -/
theorem cancel_inv_factorial_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    {n m : ℕ} {x y : R}
    (h : algebraMap ℚ R (1 / (n.factorial : ℚ)) * algebraMap ℚ R (1 / (m.factorial : ℚ)) * x =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * algebraMap ℚ R (1 / (m.factorial : ℚ)) * y) :
    x = y := by
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hunit : (n.factorial : R) * (m.factorial : R) *
      (algebraMap ℚ R (1 / (n.factorial : ℚ)) * algebraMap ℚ R (1 / (m.factorial : ℚ))) = 1 := by
    rw [← map_natCast (algebraMap ℚ R) n.factorial, ← map_natCast (algebraMap ℚ R) m.factorial,
      ← map_mul, ← map_mul, ← map_mul,
      show ((n.factorial : ℚ) * (m.factorial : ℚ)) *
          (1 / (n.factorial : ℚ) * (1 / (m.factorial : ℚ))) = 1 by field_simp [hn0, hm0],
      map_one]
  calc x = ((n.factorial : R) * (m.factorial : R)) *
          (algebraMap ℚ R (1 / (n.factorial : ℚ)) *
            algebraMap ℚ R (1 / (m.factorial : ℚ)) * x) := by rw [← mul_assoc, hunit, one_mul]
    _ = y := by rw [h, ← mul_assoc, hunit, one_mul]

end BivariateAlgebra

/-! ### Bivariate power-series algebra and factorizations (Eqs. (15)--(20)) -/

namespace MvPowerSeries

section BivariateEGFs

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Bivariate exponential generating-function factorization for degenerate Bell polynomials:
$$\sum_{m,n=0}^{\infty} \phi_{n+m,\lambda}(x) \frac{X_0^n}{n!} \frac{X_1^m}{m!} =
e^{x(e_\lambda(X_0)-1)} \exp\!\bigl(x e_\lambda(X_0)(e_\lambda(U) - 1)\bigr),$$
where $U = X_1 e_\lambda^{-\lambda}(X_0)$ (Kim--Kim Eq. (2) EGF). -/
theorem bivariate_egf_degenerateBellPoly (lam x : R) :
    (PowerSeries.mk fun d ↦
        algebraMap ℚ R (1 / (d.factorial : ℚ)) * degenerateBellPoly lam x d).subst
        ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) + MvPowerSeries.X 1) =
      (PowerSeries.mk fun l ↦
        algebraMap ℚ R (1 / (l.factorial : ℚ)) * degenerateBellPoly lam x l).subst
          (MvPowerSeries.X 0) *
        (PowerSeries.exp R).subst
          ((PowerSeries.C x * PowerSeries.degExp lam 1).subst (MvPowerSeries.X 0) *
            ((PowerSeries.degExp lam 1).subst
              ((MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R) *
                (PowerSeries.degExp lam (-lam)).subst (MvPowerSeries.X 0)) - 1)) := by
  have hX₀ : PowerSeries.HasSubst
      (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) := PowerSeries.HasSubst.X 0
  rw [← _root_.PowerSeries.exp_C_mul_degExp_sub_one,
    PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp))
      (hX₀.add (PowerSeries.HasSubst.X 1)),
    arg_degExp_subst_add,
    _root_.MvPowerSeries.subst_exp_add
      (PowerSeries.HasSubst.of_constantCoeff_zero
        (constantCoeff_C_mul_degExp_sub_one_subst_X0 lam x))
      (PowerSeries.HasSubst.of_constantCoeff_zero
        (constantCoeff_C_mul_degExp_mul_subst_U_sub_one lam x)),
    ← PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)) hX₀]

/-- Bivariate exponential generating-function factorization for fully degenerate Bell polynomials
(Eqs. (17)--(18)):
$$\sum_{m,n=0}^{\infty} \mathrm{Bel}_{n+m,\lambda}(x) \frac{X_0^n}{n!} \frac{X_1^m}{m!} =
e_\lambda(x(e_\lambda(X_0)-1))\,
e_\lambda\!\bigl(x e_\lambda(X_0)\, e_\lambda^{-\lambda}(x(e_\lambda(X_0)-1))\,
(e_\lambda(U) - 1)\bigr),$$
where $U = X_1 e_\lambda^{-\lambda}(X_0)$. -/
theorem bivariate_egf_fullyDegenerateBellPoly (lam x : R) :
    (PowerSeries.mk fun d ↦
        algebraMap ℚ R (1 / (d.factorial : ℚ)) * fullyDegenerateBellPoly lam x d).subst
        ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) + MvPowerSeries.X 1) =
      (PowerSeries.mk fun l ↦
        algebraMap ℚ R (1 / (l.factorial : ℚ)) * fullyDegenerateBellPoly lam x l).subst
          (MvPowerSeries.X 0) *
        (PowerSeries.degExp lam 1).subst
          (((PowerSeries.C x * PowerSeries.degExp lam 1 *
              (PowerSeries.invOneSubPow R 1).val.subst
                (PowerSeries.C (-lam * x) * (PowerSeries.degExp lam 1 - 1))).subst
              (MvPowerSeries.X 0)) *
            ((PowerSeries.degExp lam 1).subst
              ((MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R) *
                (PowerSeries.degExp lam (-lam)).subst (MvPowerSeries.X 0)) - 1)) := by
  have hX₀ : PowerSeries.HasSubst
      (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) := PowerSeries.HasSubst.X 0
  rw [← _root_.PowerSeries.degExp_subst_fullyDegenerateBellPoly,
    PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp))
      (hX₀.add (PowerSeries.HasSubst.X 1)),
    arg_degExp_subst_add,
    degExp_subst_add_zero lam 1 (constantCoeff_C_mul_degExp_sub_one_subst_X0 lam x)
      (constantCoeff_C_mul_degExp_mul_subst_U_sub_one lam x),
    ← PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)) hX₀,
    ← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp))
      hX₀ (PowerSeries.degExp lam (-lam)),
    ← degExp_subst_neg_lam_comp lam x,
    mul_right_comm ((PowerSeries.C x * PowerSeries.degExp lam 1).subst (MvPowerSeries.X 0)),
    ← PowerSeries.subst_mul hX₀]

/-- Bivariate exponential generating-function factorization for fully degenerate Bell numbers
(Eqs. (15)--(16)):
$$\sum_{m,n=0}^{\infty} \mathrm{Bel}_{n+m,\lambda} \frac{X_0^n}{n!} \frac{X_1^m}{m!} =
e_\lambda(e_\lambda(X_0)-1)\,
e_\lambda\!\bigl(e_\lambda(X_0)\, e_\lambda^{-\lambda}(e_\lambda(X_0)-1)\,
(e_\lambda(U) - 1)\bigr),$$
where $U = X_1 e_\lambda^{-\lambda}(X_0)$. -/
theorem bivariate_egf_fullyDegenerateBellNum (lam : R) :
    (PowerSeries.mk fun d ↦
        algebraMap ℚ R (1 / (d.factorial : ℚ)) * fullyDegenerateBellNum lam d).subst
        ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) + MvPowerSeries.X 1) =
      (PowerSeries.mk fun l ↦
        algebraMap ℚ R (1 / (l.factorial : ℚ)) * fullyDegenerateBellNum lam l).subst
          (MvPowerSeries.X 0) *
        (PowerSeries.degExp lam 1).subst
          (((PowerSeries.degExp lam 1 *
              (PowerSeries.invOneSubPow R 1).val.subst
                (PowerSeries.C (-lam) * (PowerSeries.degExp lam 1 - 1))).subst
              (MvPowerSeries.X 0)) *
            ((PowerSeries.degExp lam 1).subst
              ((MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R) *
                (PowerSeries.degExp lam (-lam)).subst (MvPowerSeries.X 0)) - 1)) := by
  simpa [fullyDegenerateBellNum_def] using bivariate_egf_fullyDegenerateBellPoly lam 1

/-- Bivariate exponential generating-function factorization for degenerate Fubini polynomials
(Eqs. (19)--(20)):
$$\sum_{m,n=0}^{\infty} F_{n+m,\lambda}(t) \frac{X_0^n}{n!} \frac{X_1^m}{m!} =
\frac{1}{1 - t(e_\lambda(X_0)-1)} \cdot
\frac{1}{1 - \frac{t e_\lambda(X_0)}{1 - t(e_\lambda(X_0)-1)} (e_\lambda(U) - 1)},$$
where $U = X_1 e_\lambda^{-\lambda}(X_0)$. -/
theorem bivariate_egf_degenerateFubiniPoly (lam t : R) :
    (PowerSeries.mk fun d ↦
        algebraMap ℚ R (1 / (d.factorial : ℚ)) * degenerateFubiniPoly lam t d).subst
        ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) + MvPowerSeries.X 1) =
      (PowerSeries.mk fun l ↦
        algebraMap ℚ R (1 / (l.factorial : ℚ)) * degenerateFubiniPoly lam t l).subst
          (MvPowerSeries.X 0) *
        (PowerSeries.invOneSubPow R 1).val.subst
          (((PowerSeries.C t * PowerSeries.degExp lam 1 *
              (PowerSeries.invOneSubPow R 1).val.subst
                (PowerSeries.C t * (PowerSeries.degExp lam 1 - 1))).subst
              (MvPowerSeries.X 0)) *
            ((PowerSeries.degExp lam 1).subst
              ((MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R) *
                (PowerSeries.degExp lam (-lam)).subst (MvPowerSeries.X 0)) - 1)) := by
  have hX₀ : PowerSeries.HasSubst
      (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) := PowerSeries.HasSubst.X 0
  rw [← _root_.PowerSeries.invOneSubPow_one_subst_degExp,
    PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp))
      (hX₀.add (PowerSeries.HasSubst.X 1)),
    arg_degExp_subst_add,
    invOneSubPow_one_subst_add_zero (constantCoeff_C_mul_degExp_sub_one_subst_X0 lam t)
      (constantCoeff_C_mul_degExp_mul_subst_U_sub_one lam t),
    ← PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)) hX₀,
    mul_right_comm ((PowerSeries.C t * PowerSeries.degExp lam 1).subst (MvPowerSeries.X 0)),
    ← PowerSeries.subst_mul hX₀]

end BivariateEGFs

end MvPowerSeries

end Papers.arxiv_2509_05761
