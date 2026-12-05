module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ahlberg, Maria Deijfen, Tiffany Y.
   Y. Lo, "Gaussian and non-Gaussian fluctuations in mean field stable matchings",
   arXiv:2510.22701v2, https://arxiv.org/abs/2510.22701. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22701.IncompleteBeta

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Riemann-Sum Asymptotics for Incomplete Beta and Bulk Variance Proxy

Riemann-sum convergence for the incomplete beta integrals $I_0(k/n)^2$ and
$I_{(\kappa_n - 1)/n}(k/n)^2$ (Lemma 7.1) and the exact limit
$n^{-(1 - 2/d)} \sum_{k = \lambda_n}^{m_n} \mathbb{E} V_{n,k} \to \gamma(d)$ for $d > 2$
(Lemma 4.7), proved under standard Lean axioms (`arXiv:2510.22701v2`). See
`Papers.arxiv_2510_22701.BulkVarianceProxyCrit` for the critical $d = 2$ case.

## Main declarations

* `Papers.arxiv_2510_22701.tendsto_riemannSum_incompleteBeta_zero`: first Riemann-sum limit
  $\frac{1}{n} \sum_{k = \kappa_n + 2}^n (k/n)^{-4} I_0(k/n)^2 \to d^2 \gamma(d)$ ($d > 2$) of
  Lemma 7.1 (`\label{LS2}`, equation `\label{sumI}`).
* `Papers.arxiv_2510_22701.tendsto_riemannSum_incompleteBeta_shifted`: second Riemann-sum limit
  $\frac{1}{n} \sum_{k = \kappa_n}^{n - 1} (k/n)^{-4} I_{(\kappa_n - 1)/n}(k/n)^2 \to
  d^2 \gamma(d)$ ($d > 2$) of Lemma 7.1 (`\label{LS2}`, equation `\label{sumI}`).
* `Papers.arxiv_2510_22701.tendsto_sum_integral_varianceProxy`: bulk variance proxy limit
  $n^{-(1 - 2/d)} \sum_{k = \lambda_n}^{m_n} \mathbb{E} V_{n,k} \to \gamma(d)$ for $d > 2$
  (Lemma 4.7).
* Shared Riemann-sum and sandwich bounds (`rpow_neg_four_le_sixteen`,
  `intervalIntegrable_incompleteBeta_sq`, `integral_incompleteBeta_sq_le_riemannSum`,
  `riemannSum_le_integral_incompleteBeta_sq`, `tendsto_lambdaCutoff_div_nat`,
  `varianceProxy_sandwich_lower`, `varianceProxy_sandwich_upper`) used by
  `Papers.arxiv_2510_22701.BulkVarianceProxyCrit`.

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`):
Section 4 Lemma 4.7 (`\label{LS}`, lines 947–954) and Section 7 Lemma 7.1 (`\label{LS2}`, equation
`\label{sumI}`, lines 1814–1897) together with the proof of Lemma 4.7 (lines 1899–1928) for
$d > 2$. See `Papers.arxiv_2510_22701.BulkVarianceProxyCrit` for the critical $d = 2$ case
(equation `\label{d2sumI}`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

private theorem sum_Icc_reflect {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a b m : ℕ}
    (ham : a ≤ m) (hbm : b ≤ m) :
    ∑ i ∈ Finset.Icc a b, f (m - i) = ∑ j ∈ Finset.Icc (m - b) (m - a), f j := by
  refine Finset.sum_bij (fun i _ ↦ m - i) (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
    (fun _ h₁ _ h₂ _ ↦ by rw [Finset.mem_Icc] at h₁ h₂; omega)
    (fun j hj ↦ ⟨m - j, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hj; omega,
      by rw [Finset.mem_Icc] at hj; omega⟩, by rw [Finset.mem_Icc] at hj; omega⟩)
    (fun _ _ ↦ rfl)

private theorem sum_Icc_sub {G : Type*} [AddCommGroup G] (f : ℕ → G) {a b : ℕ}
    (hab : a ≤ b + 1) :
    ∑ j ∈ Finset.Icc a b, (f j - f (j + 1)) = f a - f (b + 1) := by
  have hIcc : Finset.Icc a b = Finset.Ico a (b + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc]; clear hIcc
  set m := b + 1; clear_value m
  induction m with
  | zero => rw [Nat.le_zero.mp hab]; simp only [Finset.Ico_self, Finset.sum_empty, sub_self]
  | succ k ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp only [Finset.Ico_self, Finset.sum_empty, sub_self]
    · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega), sub_add_sub_cancel]

private theorem sum_Icc_sub' {G : Type*} [AddCommGroup G] (f : ℕ → G) {a b : ℕ}
    (hab : a ≤ b + 1) :
    ∑ j ∈ Finset.Icc a b, (f (j + 1) - f j) = f (b + 1) - f a := by
  simpa only [← Finset.sum_neg_distrib, neg_sub] using congrArg Neg.neg (sum_Icc_sub f hab)

private theorem sum_Icc_shift_pred {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∑ k ∈ Finset.Icc a b, f (k - 1) = ∑ j ∈ Finset.Icc (a - 1) (b - 1), f j := by
  rcases lt_or_ge b a with hba | hab
  · rw [Finset.Icc_eq_empty_of_lt hba, Finset.Icc_eq_empty_of_lt (by omega : b - 1 < a - 1),
      Finset.sum_empty, Finset.sum_empty]
  · refine Finset.sum_bij (fun k _ ↦ k - 1) (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun _ h₁ _ h₂ _ ↦ by rw [Finset.mem_Icc] at h₁ h₂; omega)
      (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hj; omega,
        by rw [Finset.mem_Icc] at hj; omega⟩, by omega⟩) (fun _ _ ↦ rfl)

/-! ### Riemann-Sum Asymptotics for $I_a(t)$ and Bulk Variance Limit (Lemmas 7.1 & 4.7) -/

private theorem rpow_neg_four_ratio {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x ^ (-4 : ℝ) = (y / x) ^ 4 * y ^ (-4 : ℝ) := by
  have hx4 : x ^ (-4 : ℝ) = (x ^ 4)⁻¹ := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]
  have hy4 : y ^ (-4 : ℝ) = (y ^ 4)⁻¹ := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy.le, Real.rpow_natCast]
  rw [hx4, hy4, div_pow]; field_simp [hx.ne', hy.ne']

/-- Elementary tail bound $t^{-4} \le 16$ for $1/2 \le t$. -/
theorem rpow_neg_four_le_sixteen {t : ℝ} (ht : 1 / 2 ≤ t) : t ^ (-4 : ℝ) ≤ 16 := by
  have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) ht
    (by norm_num : (-4 : ℝ) ≤ 0)
  rwa [show ((1 : ℝ) / 2) ^ (-4 : ℝ) = 16 by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; norm_num] at h

private theorem continuousOn_incompleteBeta {d c : ℝ} (hd : 1 < d) (hc : c ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun t : ℝ ↦ incompleteBeta d c t) (Icc 0 1) := by
  have hzero : ContinuousOn (fun t : ℝ ↦ incompleteBeta d 0 t) (Icc 0 1) := by
    rw [show (fun t : ℝ ↦ incompleteBeta d 0 t) =
        fun t : ℝ ↦ ∫ x in (0 : ℝ)..t, x ^ (1 - 1 / d) * (1 - x) ^ (1 / d - 1) from
      funext (incompleteBeta_def d 0)]
    simpa only [uIcc_of_le (zero_le_one' ℝ)] using intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_incompleteBeta_integrand hd ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
      left_mem_uIcc
  exact (hzero.sub continuousOn_const).congr fun t ht ↦
    eq_sub_of_add_eq' (incompleteBeta_zero_add hd hc ht)

/-- Interval integrability of $t \mapsto t^{-4} I_c(t)^2$ on $[a, b] \subseteq (0, 1]$. -/
theorem intervalIntegrable_incompleteBeta_sq {d c a b : ℝ} (hd : 1 < d)
    (hc : c ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (-4 : ℝ) * (incompleteBeta d c t) ^ 2) volume a b := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-4 : ℝ) * (incompleteBeta d c t) ^ 2) (Icc a b) :=
    ContinuousOn.mul (fun t ht ↦ (Real.continuousAt_rpow_const t (-4)
        (Or.inl (lt_of_lt_of_le ha ht.1).ne')).continuousWithinAt)
      (((continuousOn_incompleteBeta hd hc).mono (Icc_subset_Icc ha.le hb)).pow 2)
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hcont.integrableOn_Icc

private theorem sum_Icc_intervalIntegral_div {f : ℝ → ℝ} {n a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hint : ∀ ⦃u v : ℕ⦄, a - 1 ≤ u → u ≤ v → v ≤ b →
      IntervalIntegrable f volume ((u : ℝ) / (n : ℝ)) ((v : ℝ) / (n : ℝ))) :
    ∑ k ∈ Finset.Icc a b,
        ∫ t in (((k - 1 : ℕ) : ℝ) / (n : ℝ))..((k : ℝ) / (n : ℝ)), f t =
      ∫ t in (((a - 1 : ℕ) : ℝ) / (n : ℝ))..((b : ℝ) / (n : ℝ)), f t := by
  let g : ℕ → ℝ := fun j ↦ ∫ t in (((a - 1 : ℕ) : ℝ) / (n : ℝ))..((j : ℝ) / (n : ℝ)), f t
  have hcongr : ∑ k ∈ Finset.Icc a b,
        ∫ t in (((k - 1 : ℕ) : ℝ) / (n : ℝ))..((k : ℝ) / (n : ℝ)), f t =
      ∑ k ∈ Finset.Icc a b, (g ((k - 1) + 1) - g (k - 1)) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_Icc] at hk; dsimp [g]; rw [show k - 1 + 1 = k by omega]
      exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
        (hint (by omega) (by omega) (by omega)) (hint (by omega) (by omega) hk.2))
  rw [hcongr, sum_Icc_shift_pred (fun j ↦ g (j + 1) - g j) ha (by omega),
    sum_Icc_sub' g (by omega), show b - 1 + 1 = b by omega]
  dsimp [g]; rw [intervalIntegral.integral_same, sub_zero]

/-- Upper Riemann-sum comparison for $\int_{m/n}^1 t^{-4} I_c(t)^2\,dt$. -/
theorem integral_incompleteBeta_sq_le_riemannSum {d c : ℝ} (hd : 1 < d)
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m + 1 ≤ n) (hc0 : 0 ≤ c) (hcm : c ≤ (m : ℝ) / (n : ℝ)) :
    ∫ t in ((m : ℝ) / (n : ℝ))..1, t ^ (-4 : ℝ) * (incompleteBeta d c t) ^ 2 ≤
      (1 + (1 : ℝ) / (m : ℝ)) ^ 4 * ((1 / (n : ℝ)) *
        ∑ k ∈ Finset.Icc (m + 1) n,
          ((k : ℝ) / (n : ℝ)) ^ (-4 : ℝ) * (incompleteBeta d c ((k : ℝ) / (n : ℝ))) ^ 2) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hc1 : c ≤ 1 := hcm.trans ((div_le_one hnR).mpr (Nat.cast_le.mpr (by omega)))
  let F : ℝ → ℝ := fun t ↦ t ^ (-4 : ℝ) * (incompleteBeta d c t) ^ 2
  have hterm : ∀ k ∈ Finset.Icc (m + 1) n,
      ∫ t in (((k - 1 : ℕ) : ℝ) / (n : ℝ))..((k : ℝ) / (n : ℝ)), F t ≤
        (1 + (1 : ℝ) / (m : ℝ)) ^ 4 * ((1 / (n : ℝ)) * F ((k : ℝ) / (n : ℝ))) := by
    intro k hk; rw [Finset.mem_Icc] at hk
    set a := ((k - 1 : ℕ) : ℝ) / (n : ℝ); set b := (k : ℝ) / (n : ℝ)
    have ha_pos : 0 < a := div_pos (Nat.cast_pos.mpr (by omega)) hnR
    have hb_pos : 0 < b := div_pos (Nat.cast_pos.mpr (by omega)) hnR
    have hab : a ≤ b := div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hnR.le
    have hb1 : b ≤ 1 := (div_le_one hnR).mpr (Nat.cast_le.mpr hk.2)
    have hca : c ≤ a := hcm.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hnR.le)
    have hba : b - a = 1 / (n : ℝ) := by
      dsimp [a, b]
      rw [show (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (show k = k - 1 + 1 by omega)]
      ring
    have hmono := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_incompleteBeta_sq hd ⟨hc0, hc1⟩ ha_pos hab hb1)
      intervalIntegrable_const fun t ht ↦
        mul_le_mul (Real.rpow_le_rpow_of_nonpos ha_pos ht.1 (by norm_num))
          (pow_le_pow_left₀ (incompleteBeta_nonneg d hc0 (le_trans hca ht.1)
            (le_trans ht.2 hb1)) (incompleteBeta_mono_right hd ⟨hc0, hc1⟩
            (le_trans ha_pos.le ht.1) ht.2 hb1) 2) (sq_nonneg _) (Real.rpow_nonneg ha_pos.le _)
    rw [intervalIntegral.integral_const, smul_eq_mul, hba, rpow_neg_four_ratio ha_pos hb_pos]
      at hmono
    have hrat : b / a ≤ 1 + (1 : ℝ) / (m : ℝ) := by
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp [a, b]; rw [div_div_div_cancel_right₀ hnR.ne',
        show (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (show k = k - 1 + 1 by omega),
        add_div, div_self hk1_pos.ne']
      exact add_le_add_right
        (one_div_le_one_div_of_le hmR (Nat.cast_le.mpr (by omega : m ≤ k - 1))) 1
    refine hmono.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hrat 4)
      (mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg hb_pos.le _)
        (sq_nonneg _)))).trans_eq' (by ring))
  have hshift : ∑ k ∈ Finset.Icc (m + 1) n,
        (∫ t in (((k - 1 : ℕ) : ℝ) / (n : ℝ))..((k : ℝ) / (n : ℝ)), F t) =
      ∫ t in ((m : ℝ) / (n : ℝ))..1, F t := by
    have h := sum_Icc_intervalIntegral_div (f := F) (n := n) (a := m + 1) (b := n) (by omega) hmn
      fun u v hu huv hvn ↦ intervalIntegrable_incompleteBeta_sq hd ⟨hc0, hc1⟩
        (div_pos (Nat.cast_pos.mpr (by omega)) hnR)
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr huv) hnR.le)
        ((div_le_one hnR).mpr (Nat.cast_le.mpr hvn))
    rwa [show m + 1 - 1 = m by omega, div_self hnR.ne'] at h
  exact (hshift ▸ Finset.sum_le_sum hterm).trans_eq (by rw [← Finset.mul_sum, ← Finset.mul_sum])

/-- Lower Riemann-sum comparison for $\int_{m/n}^1 t^{-4} I_c(t)^2\,dt$. -/
theorem riemannSum_le_integral_incompleteBeta_sq {d c : ℝ} (hd : 1 < d)
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m + 1 ≤ n) (hc0 : 0 ≤ c) (hcm : c ≤ (m : ℝ) / (n : ℝ)) :
    (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc (m + 1) (n - 1),
        ((k : ℝ) / (n : ℝ)) ^ (-4 : ℝ) * (incompleteBeta d c ((k : ℝ) / (n : ℝ))) ^ 2 ≤
      (1 + (1 : ℝ) / (m : ℝ)) ^ 4 *
        ∫ t in ((m : ℝ) / (n : ℝ))..1, t ^ (-4 : ℝ) * (incompleteBeta d c t) ^ 2 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hc1 : c ≤ 1 := hcm.trans ((div_le_one hnR).mpr (Nat.cast_le.mpr (by omega)))
  let F : ℝ → ℝ := fun t ↦ t ^ (-4 : ℝ) * (incompleteBeta d c t) ^ 2
  have hterm : ∀ k ∈ Finset.Icc (m + 1) (n - 1),
      (1 / (n : ℝ)) * F ((k : ℝ) / (n : ℝ)) ≤ (1 + (1 : ℝ) / (m : ℝ)) ^ 4 *
        ∫ t in ((k : ℝ) / (n : ℝ))..(((k + 1 : ℕ) : ℝ) / (n : ℝ)), F t := by
    intro k hk; rw [Finset.mem_Icc] at hk
    set a := (k : ℝ) / (n : ℝ); set b := ((k + 1 : ℕ) : ℝ) / (n : ℝ)
    have ha_pos : 0 < a := div_pos (Nat.cast_pos.mpr (by omega)) hnR
    have hb_pos : 0 < b := div_pos (Nat.cast_pos.mpr (by omega)) hnR
    have hab : a ≤ b := div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hnR.le
    have hb1 : b ≤ 1 := (div_le_one hnR).mpr (Nat.cast_le.mpr (by omega))
    have hca : c ≤ a := hcm.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hnR.le)
    have hba : b - a = 1 / (n : ℝ) := by dsimp [a, b]; rw [Nat.cast_add_one]; ring
    have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (intervalIntegrable_incompleteBeta_sq hd ⟨hc0, hc1⟩ ha_pos hab hb1) fun t ht ↦
        mul_le_mul (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha_pos ht.1) ht.2 (by norm_num))
          (pow_le_pow_left₀ (incompleteBeta_nonneg d hc0 hca (le_trans hab hb1))
            (incompleteBeta_mono_right hd ⟨hc0, hc1⟩ ha_pos.le ht.1 (le_trans ht.2 hb1)) 2)
          (sq_nonneg _) (Real.rpow_nonneg (le_trans ha_pos.le ht.1) _)
    rw [intervalIntegral.integral_const, smul_eq_mul, hba] at hmono
    have hrat : b / a ≤ 1 + (1 : ℝ) / (m : ℝ) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      dsimp [a, b]; rw [div_div_div_cancel_right₀ hnR.ne', Nat.cast_add_one, add_div,
        div_self hk_pos.ne']
      exact add_le_add_right (one_div_le_one_div_of_le hmR (Nat.cast_le.mpr (by omega : m ≤ k))) 1
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hrat 4) hmono (mul_nonneg (by positivity)
      (mul_nonneg (Real.rpow_nonneg hb_pos.le _) (sq_nonneg _))) (by positivity)).trans_eq' ?_
    dsimp [F]; rw [rpow_neg_four_ratio ha_pos hb_pos]; ring
  have hsum_eq : ∑ k ∈ Finset.Icc (m + 1) (n - 1),
        (∫ t in ((k : ℝ) / (n : ℝ))..(((k + 1 : ℕ) : ℝ) / (n : ℝ)), F t) =
      ∫ t in (((m + 1 : ℕ) : ℝ) / (n : ℝ))..1, F t := by
    rcases eq_or_lt_of_le hmn with h_eq | h_lt
    · rw [Finset.Icc_eq_empty_of_lt (by omega : n - 1 < m + 1),
        Finset.sum_empty, h_eq, div_self hnR.ne', intervalIntegral.integral_same]
    · have hsh := sum_Icc_shift_pred (fun j ↦
        ∫ t in ((j : ℝ) / (n : ℝ))..(((j + 1 : ℕ) : ℝ) / (n : ℝ)), F t)
        (a := m + 2) (b := n) (by omega) (by omega)
      have hc : ∑ j ∈ Finset.Icc (m + 2) n,
            (∫ t in (((j - 1 : ℕ) : ℝ) / (n : ℝ))..((j : ℝ) / (n : ℝ)), F t) =
          ∑ j ∈ Finset.Icc (m + 2) n,
            (∫ t in (((j - 1 : ℕ) : ℝ) / (n : ℝ))..((((j - 1) + 1 : ℕ) : ℝ) / (n : ℝ)), F t) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Finset.mem_Icc] at hj; rw [show j - 1 + 1 = j by omega]
      have hint := sum_Icc_intervalIntegral_div (f := F) (n := n) (a := m + 2) (b := n)
        (by omega) (by omega) fun u v hu huv hvn ↦ intervalIntegrable_incompleteBeta_sq hd
          ⟨hc0, hc1⟩ (div_pos (Nat.cast_pos.mpr (by omega)) hnR)
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr huv) hnR.le)
          ((div_le_one hnR).mpr (Nat.cast_le.mpr hvn))
      rw [show m + 2 - 1 = m + 1 by omega, div_self hnR.ne'] at hint
      exact hsh.symm.trans (hc.symm.trans hint)
  have hsub_le : ∫ t in (((m + 1 : ℕ) : ℝ) / (n : ℝ))..1, F t ≤
      ∫ t in ((m : ℝ) / (n : ℝ))..1, F t := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_incompleteBeta_sq hd ⟨hc0, hc1⟩ (div_pos hmR hnR)
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hnR.le)
        ((div_le_one hnR).mpr (Nat.cast_le.mpr hmn)))
      (intervalIntegrable_incompleteBeta_sq hd ⟨hc0, hc1⟩
        (div_pos (Nat.cast_pos.mpr (by omega)) hnR) ((div_le_one hnR).mpr (Nat.cast_le.mpr hmn))
        le_rfl)
    have hnn : 0 ≤ ∫ t in ((m : ℝ) / (n : ℝ))..(((m + 1 : ℕ) : ℝ) / (n : ℝ)), F t :=
      intervalIntegral.integral_nonneg
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hnR.le) fun t ht ↦
          mul_nonneg (Real.rpow_nonneg (le_trans (by positivity) ht.1) _) (sq_nonneg _)
    linarith only [hadd, hnn]
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum hterm).trans
    (by rw [← Finset.mul_sum, hsum_eq]; exact mul_le_mul_of_nonneg_left hsub_le (by positivity))

private theorem integral_gammaIntegrand_Ioo_le {d u : ℝ} (hd : 2 < d) (hu : u ∈ Icc (0 : ℝ) 1) :
    ∫ t in Ioo (0 : ℝ) u, t ^ (-4 : ℝ) * (incompleteBeta d 0 t) ^ 2 ≤
      ((betaConst d) ^ 2 / (1 - 2 / d)) * u ^ (1 - 2 / d) := by
  have hexp : -1 < -(2 / d) := by linarith only [(div_lt_one (by linarith only [hd])).mpr hd]
  have h12d : 0 < 1 - 2 / d := by linarith only [hexp]
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · simp only [Ioo_self, setIntegral_empty, Real.zero_rpow h12d.ne', mul_zero, le_rfl]
  · refine le_trans (setIntegral_mono_on
      ((integrableOn_gammaConst_integrand hd).mono_set (Ioo_subset_Ioo_right hu.2))
      (((intervalIntegral.integrableOn_Ioo_rpow_iff hu_pos).mpr hexp).const_mul ((betaConst d) ^ 2))
      measurableSet_Ioo fun _ ht ↦ gammaIntegrand_le_all hd ⟨ht.1, le_trans ht.2.le hu.2⟩) ?_
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu.1,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl hexp),
      show -(2 / d) + 1 = 1 - 2 / d by ring, Real.zero_rpow h12d.ne', sub_zero]
    ring_nf; exact le_rfl

private theorem riemannSum_gammaIntegrand_head_le {d : ℝ} (hd : 2 < d) {n m : ℕ}
    (hn : 1 ≤ n) (hm : m ≤ n) :
    (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 m,
        ((k : ℝ) / (n : ℝ)) ^ (-4 : ℝ) * (incompleteBeta d 0 ((k : ℝ) / (n : ℝ))) ^ 2 ≤
      ((betaConst d) ^ 2 / (1 - 2 / d)) * ((m : ℝ) / (n : ℝ)) ^ (1 - 2 / d) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hexp : -1 < -(2 / d) := by linarith only [(div_lt_one (by linarith only [hd])).mpr hd]
  have h12d : 0 < 1 - 2 / d := by linarith only [hexp]
  have hneg : -(2 / d) ≤ 0 := neg_nonpos.mpr (div_nonneg (by norm_num) (by linarith only [hd]))
  rw [Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.Icc 1 m,
      (1 / (n : ℝ)) * (((k : ℝ) / (n : ℝ)) ^ (-4 : ℝ) *
          (incompleteBeta d 0 ((k : ℝ) / (n : ℝ))) ^ 2) ≤
        (betaConst d) ^ 2 *
          ∫ x in (((k - 1 : ℕ) : ℝ) / (n : ℝ))..((k : ℝ) / (n : ℝ)), x ^ (-(2 / d)) := by
    intro k hk; rw [Finset.mem_Icc] at hk
    have h1 := mul_le_mul_of_nonneg_left (gammaIntegrand_le_all hd
      ⟨div_pos (Nat.cast_pos.mpr hk.1) hnR, (div_le_one hnR).mpr (Nat.cast_le.mpr (by omega))⟩)
      (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    set a := ((k - 1 : ℕ) : ℝ) / (n : ℝ); set b := (k : ℝ) / (n : ℝ)
    have hae : (fun _ : ℝ ↦ b ^ (-(2 / d))) ≤ᵐ[volume.restrict (Icc a b)]
        fun x : ℝ ↦ x ^ (-(2 / d)) := by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ a by
        rw [ae_iff, show {x : ℝ | ¬x ≠ a} = {a} by
          ext x; simp only [mem_ofPred_eq, ne_eq, Decidable.not_not, mem_singleton_iff]]
        exact measure_singleton a] with x hx_ne hx_mem
      exact Real.rpow_le_rpow_of_nonpos
        (lt_of_le_of_lt (by positivity : 0 ≤ a) (lt_of_le_of_ne hx_mem.1 hx_ne.symm)) hx_mem.2 hneg
    have hmono := intervalIntegral.integral_mono_ae_restrict
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hnR.le) intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_rpow' hexp) hae
    rw [intervalIntegral.integral_const, smul_eq_mul, show b - a = 1 / (n : ℝ) by
      dsimp [a, b]
      rw [show (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (show k = k - 1 + 1 by omega)]
      ring] at hmono
    linarith only [h1, mul_le_mul_of_nonneg_left hmono (sq_nonneg (betaConst d))]
  refine le_trans (Finset.sum_le_sum hterm) ?_; rw [← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, mul_zero,
      Nat.cast_zero, zero_div, Real.zero_rpow h12d.ne', le_rfl]
  · rw [sum_Icc_intervalIntegral_div (n := n) (a := 1) (b := m) le_rfl hm_pos
        fun _ _ _ _ _ ↦ intervalIntegral.intervalIntegrable_rpow' hexp,
      Nat.sub_self, Nat.cast_zero, zero_div, integral_rpow (Or.inl hexp),
      show -(2 / d) + 1 = 1 - 2 / d by ring, Real.zero_rpow h12d.ne', sub_zero]
    ring_nf; exact le_rfl

private theorem integral_Ioo_split_gammaIntegrand {d u : ℝ} (hd : 2 < d)
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    ∫ t in Ioo (0 : ℝ) 1, t ^ (-4 : ℝ) * (incompleteBeta d 0 t) ^ 2 =
      (∫ t in Ioo (0 : ℝ) u, t ^ (-4 : ℝ) * (incompleteBeta d 0 t) ^ 2) +
        ∫ t in u..1, t ^ (-4 : ℝ) * (incompleteBeta d 0 t) ^ 2 := by
  have hint_all := integrableOn_gammaConst_integrand hd
  have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (-4 : ℝ) * (incompleteBeta d 0 t) ^ 2)
      (Ioc 0 u) volume :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr (hint_all.mono_set (Ioo_subset_Ioo_right hu1))
  have hdisj : Disjoint (Ioc (0 : ℝ) u) (Ioo u 1) :=
    disjoint_left.mpr fun _ h₁ h₂ ↦ not_lt_of_ge h₁.2 h₂.1
  rcases eq_or_lt_of_le hu1 with rfl | hu_lt
  · simp only [intervalIntegral.integral_same, add_zero]
  · rw [show Ioo (0 : ℝ) 1 = Ioc 0 u ∪ Ioo u 1 by
        ext t; simp only [mem_Ioo, mem_union, mem_Ioc]
        exact ⟨fun ht ↦ (le_or_gt t u).imp (⟨ht.1, ·⟩) (⟨·, ht.2⟩),
          fun h ↦ h.elim (fun ht ↦ ⟨ht.1, lt_of_le_of_lt ht.2 hu_lt⟩)
            (fun ht ↦ ⟨lt_trans hu0 ht.1, ht.2⟩)⟩,
      setIntegral_union hdisj measurableSet_Ioo h1 (hint_all.mono_set (Ioo_subset_Ioo_left hu0.le)),
      integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hu1,
      integral_Ioc_eq_integral_Ioo]

/-- First Riemann-sum convergence in Lemma 7.1: for $d > 2$ and $\kappa_n \ge 1$
eventually with $\kappa_n / n \to 0$,
$\frac{1}{n} \sum_{k = \kappa_n + 2}^n (k/n)^{-4} I_0(k/n)^2 \to d^2 \gamma(d)$. -/
theorem tendsto_riemannSum_incompleteBeta_zero {d : ℝ} {κ : ℕ → ℕ} (hd : 2 < d)
    (hκ1 : ∀ᶠ n in atTop, 1 ≤ κ n)
    (hκ_div : Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc (κ n + 2) n,
        ((k : ℝ) / (n : ℝ)) ^ (-4 : ℝ) * (incompleteBeta d 0 ((k : ℝ) / (n : ℝ))) ^ 2)
      atTop (𝓝 (d ^ 2 * gammaConst d)) := by
  have hd1 : 1 < d := by linarith only [hd]
  have hd_pos : 0 < d := by linarith only [hd]
  have h12d : 0 < 1 - 2 / d := by linarith only [(div_lt_one hd_pos).mpr hd]
  let F : ℝ → ℝ := fun t ↦ t ^ (-4 : ℝ) * (incompleteBeta d 0 t) ^ 2
  have htarget : d ^ 2 * gammaConst d = ∫ t in Ioo (0 : ℝ) 1, F t := by
    rw [gammaConst_def, ← mul_assoc, mul_one_div_cancel (pow_ne_zero 2 hd_pos.ne'), one_mul]
  let M : ℕ → ℕ := fun n ↦ max (κ n + 2) (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 2)) + 1)
  have hM_top : Tendsto (fun n ↦ (M n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (Nat.lt_floor_add_one _).le.trans (by
      exact_mod_cast le_max_right (κ n + 2) (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 2)) + 1)))
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
  have h_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hM_div : Tendsto (fun n ↦ (M n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h_up : Tendsto (fun n : ℕ ↦ (κ n : ℝ) / (n : ℝ) + 3 * ((1 : ℝ) / (n : ℝ)) +
        (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero, add_zero] using ((hκ_div.add (h_inv.const_mul 3)).add
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_up
      (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hM_le : (M n : ℝ) ≤ (κ n : ℝ) + 3 + (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : (M n : ℝ) ≤
          ((κ n + 2 : ℕ) : ℝ) + ((Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 2)) + 1 : ℕ) : ℝ) := by
        exact_mod_cast max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      push_cast at h1
      linarith only [h1, Nat.floor_le (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2))]
    exact (div_le_div_of_nonneg_right hM_le hnR.le).trans_eq (by
      rw [add_div, add_div, ← Real.rpow_sub_one hnR.ne',
        show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by ring]; ring)
  have hM_inv : Tendsto (fun n ↦ (1 : ℝ) / (M n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hM_top
  set K : ℝ := (betaConst d) ^ 2 / (1 - 2 / d)
  have hK_pow : Tendsto (fun n ↦ K * ((M n : ℝ) / (n : ℝ)) ^ (1 - 2 / d)) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun u : ℝ ↦ K * u ^ (1 - 2 / d)) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 0 (1 - 2 / d) (Or.inr h12d.le))
    simpa only [Function.comp_def, Real.zero_rpow h12d.ne', mul_zero] using
      hcont.tendsto.comp hM_div
  set L : ℕ → ℝ := fun n ↦ ((d ^ 2 * gammaConst d) - K * ((M n : ℝ) / (n : ℝ)) ^ (1 - 2 / d)) /
    (1 + (1 : ℝ) / (M n : ℝ)) ^ 4
  set U : ℕ → ℝ := fun n ↦ K * ((M n : ℝ) / (n : ℝ)) ^ (1 - 2 / d) +
    (1 + (1 : ℝ) / (M n : ℝ)) ^ 4 * (d ^ 2 * gammaConst d) + (1 / (n : ℝ)) * F 1
  have hL_lim : Tendsto L atTop (𝓝 (d ^ 2 * gammaConst d)) := by
    simpa only [Pi.div_def, L, sub_zero, add_zero, one_pow, div_one] using
      ((tendsto_const_nhds (x := d ^ 2 * gammaConst d)).sub hK_pow).div
        (((tendsto_const_nhds (x := (1 : ℝ))).add hM_inv).pow 4) (by norm_num)
  have hU_lim : Tendsto U atTop (𝓝 (d ^ 2 * gammaConst d)) := by
    simpa only [add_zero, zero_add, one_pow, one_mul, zero_mul] using
      (hK_pow.add ((((tendsto_const_nhds (x := (1 : ℝ))).add hM_inv).pow 4).mul_const
        (d ^ 2 * gammaConst d))).add (h_inv.mul_const (F 1))
  have hev : ∀ᶠ n : ℕ in atTop, 8 ≤ n ∧ M n + 1 ≤ n := by
    filter_upwards [hκ1, hM_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      eventually_ge_atTop 8] with n _ hM_q hn8
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h4 : 4 * M n < n := by
      have h1 := mul_lt_mul_of_pos_left ((div_lt_iff₀ hnR).mp hM_q) (by norm_num : (0 : ℝ) < 4)
      rw [← mul_assoc, show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_mul] at h1
      exact_mod_cast h1
    exact ⟨hn8, by omega⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_lim hU_lim ?_ ?_
  · filter_upwards [hev] with n ⟨hn8, hM1_le⟩
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_pos : 1 ≤ M n := le_trans (by omega) (le_max_right _ _)
    have hκM : κ n + 2 ≤ M n := le_max_left _ _
    have hriem := integral_incompleteBeta_sq_le_riemannSum hd1 hM_pos hM1_le le_rfl (by positivity)
    have hsum_int : ∫ t in ((M n : ℝ) / (n : ℝ))..1, F t ≤
        (1 + (1 : ℝ) / (M n : ℝ)) ^ 4 *
          ((1 / (n : ℝ)) * ∑ k ∈ Finset.Icc (κ n + 2) n, F ((k : ℝ) / (n : ℝ))) :=
      hriem.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_left (by omega : κ n + 2 ≤ M n + 1))
          fun _ _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _))
        (by positivity)) (by positivity))
    have hsplit := integral_Ioo_split_gammaIntegrand hd (div_pos (Nat.cast_pos.mpr hM_pos) hnR)
      ((div_le_one hnR).mpr (Nat.cast_le.mpr (by omega)))
    have hhead := integral_gammaIntegrand_Ioo_le (u := (M n : ℝ) / (n : ℝ)) hd
      ⟨by positivity, (div_le_one hnR).mpr (Nat.cast_le.mpr (by omega))⟩
    dsimp [L]; rw [div_le_iff₀ (by positivity), htarget]; dsimp [F, K] at hsum_int ⊢
    linarith only [hsplit, hhead, hsum_int]
  · filter_upwards [hev] with n ⟨hn8, hM1_le⟩
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_pos : 1 ≤ M n := le_trans (by omega) (le_max_right _ _)
    have hκM : κ n + 2 ≤ M n := le_max_left _ _
    have hsplit1 : Finset.Icc (κ n + 2) n =
        Finset.Icc (κ n + 2) (M n) ∪ insert n (Finset.Icc (M n + 1) (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
    have hdisj1 : Disjoint (Finset.Icc (κ n + 2) (M n))
        (insert n (Finset.Icc (M n + 1) (n - 1))) := Finset.disjoint_left.mpr fun k h₁ h₂ ↦ by
      simp only [Finset.mem_Icc, Finset.mem_insert] at h₁ h₂; omega
    have hpart_head : (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc (κ n + 2) (M n), F ((k : ℝ) / (n : ℝ)) ≤
        K * ((M n : ℝ) / (n : ℝ)) ^ (1 - 2 / d) :=
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_left (by omega)) fun _ _ _ ↦
          mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)) (by positivity)).trans
        (riemannSum_gammaIntegrand_head_le hd (by omega) (by omega))
    have hsub_le : ∫ t in ((M n : ℝ) / (n : ℝ))..1, F t ≤ d ^ 2 * gammaConst d := by
      have hsp := integral_Ioo_split_gammaIntegrand hd (div_pos (Nat.cast_pos.mpr hM_pos) hnR)
        ((div_le_one hnR).mpr (Nat.cast_le.mpr (by omega)))
      have hnn : 0 ≤ ∫ t in Ioo (0 : ℝ) ((M n : ℝ) / (n : ℝ)), F t :=
        setIntegral_nonneg measurableSet_Ioo fun _ ht ↦
          mul_nonneg (Real.rpow_nonneg ht.1.le _) (sq_nonneg _)
      rw [htarget]; linarith only [hsp, hnn]
    have hpart_mid : (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc (M n + 1) (n - 1), F ((k : ℝ) / (n : ℝ)) ≤
        (1 + (1 : ℝ) / (M n : ℝ)) ^ 4 * (d ^ 2 * gammaConst d) :=
      (riemannSum_le_integral_incompleteBeta_sq hd1 hM_pos hM1_le le_rfl (by positivity)).trans
        (mul_le_mul_of_nonneg_left hsub_le (by positivity))
    dsimp [U]; change (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc (κ n + 2) n, F ((k : ℝ) / (n : ℝ)) ≤ _
    rw [hsplit1, Finset.sum_union hdisj1,
      Finset.sum_insert (fun h ↦ by simp only [Finset.mem_Icc] at h; omega), div_self hnR.ne']
    linarith only [hpart_head, hpart_mid]

private theorem riemannSum_shifted_diff_tendsto_zero {d : ℝ} {κ : ℕ → ℕ} (hd : 2 < d)
    (hκ_div : Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hev_n : ∀ᶠ n : ℕ in atTop, 1 ≤ κ n ∧ κ n + 2 ≤ n) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc (κ n) (n - 1),
        ((k : ℝ) / (n : ℝ)) ^ (-4 : ℝ) * ((incompleteBeta d 0 ((k : ℝ) / (n : ℝ))) ^ 2 -
          (incompleteBeta d (((κ n - 1 : ℕ) : ℝ) / (n : ℝ)) ((k : ℝ) / (n : ℝ))) ^ 2))
      atTop (𝓝 0) := by
  have hd1 : 1 < d := by linarith only [hd]
  have hd_pos : 0 < d := by linarith only [hd]
  have h12d : 0 < 1 - 2 / d := by linarith only [(div_lt_one hd_pos).mpr hd]
  set K₂ : ℝ := 2 * (betaConst d) ^ 2 / (1 + 1 / d)
  have hK₂_lim : Tendsto (fun n : ℕ ↦ K₂ * ((κ n : ℝ) / (n : ℝ)) ^ (1 - 2 / d)) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun u : ℝ ↦ K₂ * u ^ (1 - 2 / d)) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const 0 (1 - 2 / d) (Or.inr h12d.le))
    simpa only [Function.comp_def, Real.zero_rpow h12d.ne', mul_zero] using
      hcont.tendsto.comp hκ_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hK₂_lim ?_ ?_
  · filter_upwards [hev_n] with n ⟨_, hκn_le⟩
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk
    have hbk : ((κ n - 1 : ℕ) : ℝ) / (n : ℝ) ≤ (k : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hnR.le
    have hk1 : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnR).mpr (Nat.cast_le.mpr (by omega))
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (sub_nonneg.mpr (pow_le_pow_left₀
      (incompleteBeta_nonneg d (by positivity) hbk hk1)
      (incompleteBeta_anti_left hd1 le_rfl (by positivity) (le_trans hbk hk1) ⟨by positivity, hk1⟩)
      2))
  · filter_upwards [hev_n] with n ⟨hκn1, hκn_le⟩
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rcases eq_or_lt_of_le hκn1 with hκ_eq | hκ2
    · have h0 : ((κ n - 1 : ℕ) : ℝ) / (n : ℝ) = 0 := by
        rw [← hκ_eq, Nat.sub_self, Nat.cast_zero, zero_div]
      simp only [h0, sub_self, mul_zero, Finset.sum_const_zero]
      have := betaConst_pos hd1; positivity
    · set bn : ℝ := ((κ n - 1 : ℕ) : ℝ) / (n : ℝ)
      have hbn_pos : 0 < bn := div_pos (Nat.cast_pos.mpr (by omega)) hnR
      have hbn_le : bn ≤ (κ n : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hnR.le
      have hbn_le1 : bn ≤ 1 := (div_le_one hnR).mpr (Nat.cast_le.mpr (by omega))
      have h0Icc : ∀ {u v : ℝ}, 0 < u → u ≤ v → (0 : ℝ) ∉ uIcc u v := fun hu huv ↦ by
        rw [uIcc_of_le huv]; intro h; linarith only [hu, h.1]
      have hterm : ∀ k ∈ Finset.Icc (κ n) (n - 1),
          (1 / (n : ℝ)) * (((k : ℝ) / (n : ℝ)) ^ (-4 : ℝ) *
              ((incompleteBeta d 0 ((k : ℝ) / (n : ℝ))) ^ 2 -
                (incompleteBeta d bn ((k : ℝ) / (n : ℝ))) ^ 2)) ≤
            2 * (betaConst d) ^ 2 * bn ^ (2 - 1 / d) *
              ∫ x in (((k - 1 : ℕ) : ℝ) / (n : ℝ))..((k : ℝ) / (n : ℝ)), x ^ (-2 - 1 / d) := by
        intro k hk; rw [Finset.mem_Icc] at hk
        set a := ((k - 1 : ℕ) : ℝ) / (n : ℝ); set b := (k : ℝ) / (n : ℝ)
        have ha_pos : 0 < a := div_pos (Nat.cast_pos.mpr (by omega)) hnR
        have hb_pos : 0 < b := div_pos (Nat.cast_pos.mpr (by omega)) hnR
        have hab : a ≤ b := div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hnR.le
        have hb1 : b ≤ 1 := (div_le_one hnR).mpr (Nat.cast_le.mpr (by omega))
        have hdiff_sq : (incompleteBeta d 0 b) ^ 2 - (incompleteBeta d bn b) ^ 2 ≤
            2 * incompleteBeta d 0 b * incompleteBeta d 0 bn := by
          have hsub : incompleteBeta d 0 b - incompleteBeta d bn b = incompleteBeta d 0 bn :=
            (eq_sub_of_add_eq (incompleteBeta_zero_add hd1 ⟨hbn_pos.le, hbn_le1⟩
              ⟨hb_pos.le, hb1⟩)).symm
          have hanti := incompleteBeta_anti_left hd1 le_rfl hbn_pos.le hbn_le1 ⟨hb_pos.le, hb1⟩
          rw [show (incompleteBeta d 0 b) ^ 2 - (incompleteBeta d bn b) ^ 2 =
            (incompleteBeta d 0 b + incompleteBeta d bn b) * incompleteBeta d 0 bn by
              rw [← hsub]; ring]
          exact mul_le_mul_of_nonneg_right (by linarith only [hanti])
            (incompleteBeta_nonneg d le_rfl hbn_pos.le hbn_le1)
        have hpt : b ^ (-4 : ℝ) * ((incompleteBeta d 0 b) ^ 2 - (incompleteBeta d bn b) ^ 2) ≤
            2 * (betaConst d) ^ 2 * bn ^ (2 - 1 / d) * b ^ (-2 - 1 / d) := by
          have hIb := incompleteBeta_zero_le_all hd1 ⟨hb_pos.le, hb1⟩
          have hIbn := incompleteBeta_zero_le_all hd1 ⟨hbn_pos.le, hbn_le1⟩
          refine (mul_le_mul_of_nonneg_left (hdiff_sq.trans (mul_le_mul
            (mul_le_mul_of_nonneg_left hIb (by norm_num)) hIbn
            (incompleteBeta_nonneg d le_rfl hbn_pos.le hbn_le1)
            (by have := betaConst_pos hd1; positivity))) (Real.rpow_nonneg hb_pos.le _)).trans_eq ?_
          rw [show b ^ (-4 : ℝ) * (2 * (betaConst d * b ^ (2 - 1 / d)) *
              (betaConst d * bn ^ (2 - 1 / d))) = 2 * (betaConst d) ^ 2 * bn ^ (2 - 1 / d) *
                (b ^ (-4 : ℝ) * b ^ (2 - 1 / d)) by ring,
            ← Real.rpow_add hb_pos, show (-4 : ℝ) + (2 - 1 / d) = -2 - 1 / d by ring]
        have hba : b - a = 1 / (n : ℝ) := by
          dsimp [a, b]
          rw [show (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (show k = k - 1 + 1 by omega)]
          ring
        have hmono := intervalIntegral.integral_mono_on hab
          (intervalIntegrable_const (μ := volume) (c := b ^ (-2 - 1 / d)))
          (intervalIntegral.intervalIntegrable_rpow (Or.inr (h0Icc ha_pos hab))) fun t ht ↦
            Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le ha_pos ht.1) ht.2
              (by linarith only [div_pos one_pos hd_pos])
        rw [intervalIntegral.integral_const, smul_eq_mul, hba] at hmono
        exact (mul_le_mul_of_nonneg_left hpt (by positivity)).trans (le_trans (le_of_eq (by ring))
          (mul_le_mul_of_nonneg_left hmono (by positivity)))
      rw [Finset.mul_sum]; refine (Finset.sum_le_sum hterm).trans ?_; rw [← Finset.mul_sum]
      have hsum_int : ∑ k ∈ Finset.Icc (κ n) (n - 1),
            (∫ x in (((k - 1 : ℕ) : ℝ) / (n : ℝ))..((k : ℝ) / (n : ℝ)), x ^ (-2 - 1 / d)) =
          ∫ x in bn..(((n - 1 : ℕ) : ℝ) / (n : ℝ)), x ^ (-2 - 1 / d) :=
        sum_Icc_intervalIntegral_div hκn1 (by omega) fun u v hu huv hvn ↦
          intervalIntegral.intervalIntegrable_rpow (Or.inr (h0Icc
            (div_pos (Nat.cast_pos.mpr (by omega)) hnR)
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr huv) hnR.le)))
      have hint_eval : ∫ x in bn..(((n - 1 : ℕ) : ℝ) / (n : ℝ)), x ^ (-2 - 1 / d) ≤
          bn ^ (-1 - 1 / d) / (1 + 1 / d) := by
        rw [integral_rpow (Or.inr ⟨by linarith only [div_pos one_pos hd_pos], h0Icc hbn_pos
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hnR.le)⟩),
          show (-2 - 1 / d) + 1 = -1 - 1 / d by ring,
          show (-1 - 1 / d : ℝ) = -(1 + 1 / d) by ring, div_neg, ← neg_div, neg_sub]
        have hnn : 0 ≤ (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (-(1 + 1 / d)) :=
          Real.rpow_nonneg (by positivity) _
        exact div_le_div_of_nonneg_right (by linarith only [hnn]) (by positivity)
      rw [hsum_int]
      exact (mul_le_mul_of_nonneg_left hint_eval (by positivity)).trans ((le_of_eq (by
        rw [show 2 * (betaConst d) ^ 2 * bn ^ (2 - 1 / d) * (bn ^ (-1 - 1 / d) / (1 + 1 / d)) =
            K₂ * (bn ^ (2 - 1 / d) * bn ^ (-1 - 1 / d)) by dsimp [K₂]; ring,
          ← Real.rpow_add hbn_pos, show (2 - 1 / d) + (-1 - 1 / d) = 1 - 2 / d by ring])).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hbn_pos.le hbn_le h12d.le)
          (by have := betaConst_pos hd1; positivity)))

/-- Second Riemann-sum convergence in Lemma 7.1: for $d > 2$ and $\kappa_n \ge 1$
eventually with $\kappa_n / n \to 0$,
$\frac{1}{n} \sum_{k = \kappa_n}^{n - 1} (k/n)^{-4} I_{(\kappa_n - 1)/n}(k/n)^2 \to d^2 \gamma(d)$.
-/
theorem tendsto_riemannSum_incompleteBeta_shifted {d : ℝ} {κ : ℕ → ℕ} (hd : 2 < d)
    (hκ1 : ∀ᶠ n in atTop, 1 ≤ κ n)
    (hκ_div : Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc (κ n) (n - 1),
        ((k : ℝ) / (n : ℝ)) ^ (-4 : ℝ) *
          (incompleteBeta d (((κ n - 1 : ℕ) : ℝ) / (n : ℝ)) ((k : ℝ) / (n : ℝ))) ^ 2)
      atTop (𝓝 (d ^ 2 * gammaConst d)) := by
  have hd_pos : 0 < d := by linarith only [hd]
  have h12d : 0 < 1 - 2 / d := by linarith only [(div_lt_one hd_pos).mpr hd]
  let F : ℝ → ℝ := fun t ↦ t ^ (-4 : ℝ) * (incompleteBeta d 0 t) ^ 2
  have h_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hsingle : ∀ c : ℕ → ℕ, (∀ᶠ n in atTop, 1 ≤ c n ∧ c n ≤ n) →
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * F ((c n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    intro c hc
    have htop :
        Tendsto (fun n : ℕ ↦ (betaConst d) ^ 2 * (n : ℝ) ^ (-(1 - 2 / d))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop h12d).comp tendsto_natCast_atTop_atTop).const_mul
          ((betaConst d) ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
      (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)))
      ?_
    filter_upwards [hc, eventually_ge_atTop 1] with n ⟨hc1, hcn⟩ hn1
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have h1 := mul_le_mul_of_nonneg_left (gammaIntegrand_le_all hd
      ⟨div_pos (Nat.cast_pos.mpr hc1) hnR, (div_le_one hnR).mpr (Nat.cast_le.mpr hcn)⟩)
      (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    have h2 : ((c n : ℝ) / (n : ℝ)) ^ (-(2 / d)) ≤ (1 / (n : ℝ)) ^ (-(2 / d)) :=
      Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr hnR)
        (div_le_div_of_nonneg_right (Nat.one_le_cast.mpr hc1) hnR.le)
        (neg_nonpos.mpr (div_nonneg (by norm_num) hd_pos.le))
    refine (h1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h2 (sq_nonneg (betaConst d))) (by positivity))).trans_eq ?_
    rw [one_div, Real.inv_rpow hnR.le, ← Real.rpow_neg hnR.le, mul_left_comm,
      ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hnR]; congr 2; ring
  have hev_n : ∀ᶠ n : ℕ in atTop, 1 ≤ κ n ∧ κ n + 2 ≤ n := by
    filter_upwards [hκ1, hκ_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      eventually_ge_atTop 8] with n hκn1 hq hn8
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h4 : 4 * κ n < n := by
      have h1 := mul_lt_mul_of_pos_left ((div_lt_iff₀ hnR).mp hq) (by norm_num : (0 : ℝ) < 4)
      rw [← mul_assoc, show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_mul] at h1
      exact_mod_cast h1
    exact ⟨hκn1, by omega⟩
  have hA_prime : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
      ∑ k ∈ Finset.Icc (κ n) (n - 1), F ((k : ℝ) / (n : ℝ))) atTop (𝓝 (d ^ 2 * gammaConst d)) := by
    have hcomb := ((tendsto_riemannSum_incompleteBeta_zero hd hκ1 hκ_div).add
      (hsingle κ (hev_n.mono fun _ h ↦ ⟨h.1, by omega⟩))).add
      ((hsingle (fun n ↦ κ n + 1) (hev_n.mono fun _ h ↦ ⟨by omega, by omega⟩)).sub
        (h_inv.mul_const (F 1)))
    rw [show d ^ 2 * gammaConst d + 0 + (0 - 0 * F 1) = d ^ 2 * gammaConst d by ring] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hev_n] with n ⟨_, hκn_le⟩
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum1 : ∑ k ∈ Finset.Icc (κ n) n, F ((k : ℝ) / (n : ℝ)) =
        F ((κ n : ℝ) / (n : ℝ)) + F (((κ n + 1 : ℕ) : ℝ) / (n : ℝ)) +
          ∑ k ∈ Finset.Icc (κ n + 2) n, F ((k : ℝ) / (n : ℝ)) := by
      rw [show Finset.Icc (κ n) n = insert (κ n) (insert (κ n + 1) (Finset.Icc (κ n + 2) n)) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (fun h ↦ by simp only [Finset.mem_insert, Finset.mem_Icc] at h; omega),
        Finset.sum_insert (fun h ↦ by rw [Finset.mem_Icc] at h; omega), add_assoc]
    have hsum2 : ∑ k ∈ Finset.Icc (κ n) n, F ((k : ℝ) / (n : ℝ)) =
        F 1 + ∑ k ∈ Finset.Icc (κ n) (n - 1), F ((k : ℝ) / (n : ℝ)) := by
      rw [show Finset.Icc (κ n) n = insert n (Finset.Icc (κ n) (n - 1)) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (fun h ↦ by rw [Finset.mem_Icc] at h; omega), div_self hnR.ne']
    have hmul := congrArg ((1 / (n : ℝ)) * ·) (hsum1.symm.trans hsum2)
    change 1 / (n : ℝ) * ∑ k ∈ Finset.Icc (κ n + 2) n, F ((k : ℝ) / (n : ℝ)) +
        1 / (n : ℝ) * F ((κ n : ℝ) / (n : ℝ)) +
        (1 / (n : ℝ) * F (((κ n + 1 : ℕ) : ℝ) / (n : ℝ)) - 1 / (n : ℝ) * F 1) =
      1 / (n : ℝ) * ∑ k ∈ Finset.Icc (κ n) (n - 1), F ((k : ℝ) / (n : ℝ))
    linarith only [hmul]
  have hsub := hA_prime.sub (riemannSum_shifted_diff_tendsto_zero hd hκ_div hev_n)
  rw [sub_zero] at hsub
  refine hsub.congr fun n ↦ ?_
  dsimp [F]; rw [← mul_sub, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)

private theorem rpow_variance_alg (d : ℝ) (n a b : ℕ) (hd_ne : d ≠ 0) (hn : 1 ≤ n)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((n : ℝ) ^ (2 - 1 / d)) ^ 2 / (d ^ 2 * (b : ℝ) ^ 4) / (n : ℝ) ^ (1 - 2 / d) =
      ((a : ℝ) / (b : ℝ)) ^ 4 * (1 / d ^ 2) * ((1 / (n : ℝ)) * ((a : ℝ) / (n : ℝ)) ^ (-4 : ℝ)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hpow1 : ((n : ℝ) ^ (2 - 1 / d)) ^ 2 / (n : ℝ) ^ (1 - 2 / d) = (n : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (2 - 1 / d)) 2, ← Real.rpow_mul hnR.le,
      ← Real.rpow_sub hnR, show (2 - 1 / d) * ((2 : ℕ) : ℝ) - (1 - 2 / d) = ((3 : ℕ) : ℝ) by
        push_cast; ring,
      Real.rpow_natCast]
  have hpow2 : ((a : ℝ) / (n : ℝ)) ^ (-4 : ℝ) = ((n : ℝ) / (a : ℝ)) ^ 4 := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast, ← inv_pow, inv_div]
  rw [hpow2, div_right_comm, hpow1]; field_simp [hnR.ne', haR.ne', hbR.ne', hd_ne]

private theorem two_le_lambdaCutoff {α : ℝ} {n : ℕ} (hα0 : 0 < α) (hn16 : 16 ≤ n) :
    2 ≤ lambdaCutoff α n := by
  rw [lambdaCutoff_def]
  have h1 : (2 : ℝ) = (4 : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast 2 2, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : (4 : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow (by norm_num) (Nat.cast_le.mpr (by omega : 4 ≤ n)) (by positivity)
  have h3 : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + α) :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) (by linarith only [hα0])
  exact_mod_cast le_trans (by linarith only [h1, h2, h3] : (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + α))
    (Nat.le_ceil _)

/-- Vanishing ratio $\lambda_n / n \to 0$ when $\alpha < 1/2$. -/
theorem tendsto_lambdaCutoff_div_nat {α : ℝ} (hα : α < 1 / 2) :
    Tendsto (fun n : ℕ ↦ (lambdaCutoff α n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hr : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2 + α - 1)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by linarith only [hα] : 0 < (1 : ℝ) / 2 - α)).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ by dsimp [Function.comp_def]; congr 1; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hr.add tendsto_one_div_atTop_nhds_zero_nat)
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [lambdaCutoff_def]
  exact (div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hnR.le).trans_eq
    (by rw [add_div, ← Real.rpow_sub_one hnR.ne'])

/-- Lower sandwich bound for $n^{-(1 - 2/d)} \sum_{k = \lambda_n}^{m_n} \mathbb{E} V_{n,k}$. -/
theorem varianceProxy_sandwich_lower {d α : ℝ} {κ : ℕ → ℕ}
    (hd1 : 1 < d) (hα0 : 0 < α) {n : ℕ}
    (hκn1 : 1 ≤ κ n) (hκn_q : (κ n : ℝ) / (n : ℝ) < 1 / 4)
    (hlam_q : (lambdaCutoff α n : ℝ) / (n : ℝ) < 1 / 4) (hn16 : 16 ≤ n) :
    (1 / (1 + (1 : ℝ) / (κ n : ℝ))) ^ 4 * (1 / d ^ 2) *
        ((1 / (n : ℝ)) * (∑ j ∈ Finset.Icc (κ n) (n - 1),
          ((j : ℝ) / (n : ℝ)) ^ (-4 : ℝ) *
            (incompleteBeta d (((κ n - 1 : ℕ) : ℝ) / (n : ℝ)) ((j : ℝ) / (n : ℝ))) ^ 2) -
          ((lambdaCutoff α n : ℝ) / (n : ℝ)) * (16 * (incompleteBeta d 0 1) ^ 2)) ≤
      (∑ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
        ∫ ω, varianceProxy d (κ n) k ω ∂expResampleMeasure n) / (n : ℝ) ^ (1 - 2 / d) := by
  have hd_pos : 0 < d := by linarith only [hd1]
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hκR : (0 : ℝ) < (κ n : ℝ) := Nat.cast_pos.mpr hκn1
  have hlam_ge2 : 2 ≤ lambdaCutoff α n := two_le_lambdaCutoff hα0 hn16
  have hsum_lt_n : lambdaCutoff α n + κ n < n := Nat.cast_lt.mp
    (show ((lambdaCutoff α n + κ n : ℕ) : ℝ) < (n : ℝ) by
      push_cast; linarith only [(div_lt_iff₀ hnR).mp hlam_q, (div_lt_iff₀ hnR).mp hκn_q])
  set bn : ℝ := ((κ n - 1 : ℕ) : ℝ) / (n : ℝ)
  have hterm_ge : ∀ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
      (1 / (1 + (1 : ℝ) / (κ n : ℝ))) ^ 4 * (1 / d ^ 2) *
          ((1 / (n : ℝ)) * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (-4 : ℝ) *
            (incompleteBeta d bn (((n - k : ℕ) : ℝ) / (n : ℝ))) ^ 2) ≤
        (∫ ω, varianceProxy d (κ n) k ω ∂expResampleMeasure n) / (n : ℝ) ^ (1 - 2 / d) := by
    intro k hk; rw [Finset.mem_Icc] at hk
    have hkm : k ≤ n - κ n := by simpa only [bulkCutoff_def] using hk.2
    rw [integral_varianceProxy d (by omega) (by omega)]
    have hsq_ge := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hnR.le _)
      (incompleteBeta_nonneg d (by positivity)
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hnR.le)
        ((div_le_one hnR).mpr (Nat.cast_le.mpr (by omega)))))
      (incompleteBeta_le_xiSum hd1 hκn1 (le_trans hlam_ge2 hk.1) hk.2) 2
    set j := n - k
    have hrat4 : (1 / (1 + (1 : ℝ) / (κ n : ℝ))) ^ 4 ≤ ((j : ℝ) / ((j + 1 : ℕ) : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by
        rw [Nat.cast_add_one, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (1 : ℝ) ≤ (1 : ℝ) / (κ n : ℝ) * (j : ℝ) := by
          rw [one_div_mul_eq_div, one_le_div hκR]; exact Nat.cast_le.mpr (by omega)
        linarith only [this]) 4
    rw [show n - k + 1 = j + 1 by omega]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrat4 (by positivity))
      (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
        (sq_nonneg _))) ?_
    refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hsq_ge (by positivity))
      (Real.rpow_nonneg hnR.le _)).trans_eq' ?_
    rw [mul_pow, mul_div_right_comm, mul_div_right_comm _ _ ((n : ℝ) ^ (1 - 2 / d)),
      rpow_variance_alg d n j (j + 1) hd_pos.ne' (by omega) (by omega) (by omega)]; ring
  rw [Finset.sum_div]; refine le_trans ?_ (Finset.sum_le_sum hterm_ge)
  rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hreindex : ∑ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
        ((1 / (n : ℝ)) * (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (-4 : ℝ) *
          (incompleteBeta d bn (((n - k : ℕ) : ℝ) / (n : ℝ))) ^ 2) =
      (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc (κ n) (n - lambdaCutoff α n),
        ((j : ℝ) / (n : ℝ)) ^ (-4 : ℝ) * (incompleteBeta d bn ((j : ℝ) / (n : ℝ))) ^ 2 := by
    rw [bulkCutoff_def, Finset.mul_sum]
    have h := sum_Icc_reflect (fun j ↦ (1 / (n : ℝ)) * (((j : ℝ) / (n : ℝ)) ^ (-4 : ℝ) *
      (incompleteBeta d bn ((j : ℝ) / (n : ℝ))) ^ 2)) (by omega : lambdaCutoff α n ≤ n)
      (by omega : n - κ n ≤ n)
    rw [show n - (n - κ n) = κ n by omega] at h; simpa only [mul_assoc] using h
  rw [hreindex]
  have htail : (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc (n - lambdaCutoff α n + 1) (n - 1),
        ((j : ℝ) / (n : ℝ)) ^ (-4 : ℝ) * (incompleteBeta d bn ((j : ℝ) / (n : ℝ))) ^ 2 ≤
      ((lambdaCutoff α n : ℝ) / (n : ℝ)) * (16 * (incompleteBeta d 0 1) ^ 2) := by
    have hterm_tail : ∀ j ∈ Finset.Icc (n - lambdaCutoff α n + 1) (n - 1),
        ((j : ℝ) / (n : ℝ)) ^ (-4 : ℝ) * (incompleteBeta d bn ((j : ℝ) / (n : ℝ))) ^ 2 ≤
          16 * (incompleteBeta d 0 1) ^ 2 := by
      intro j hj; rw [Finset.mem_Icc] at hj
      have hj_half : (1 / 2 : ℝ) ≤ (j : ℝ) / (n : ℝ) := (le_div_iff₀ hnR).mpr (by
        have : ((n - lambdaCutoff α n + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj.1
        rw [Nat.cast_add, Nat.cast_sub (by omega)] at this
        linarith only [this, (div_lt_iff₀ hnR).mp hlam_q])
      have hj4 := rpow_neg_four_le_sixteen hj_half
      have hj_le1 : (j : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnR).mpr (Nat.cast_le.mpr (by omega))
      have hbn_le : bn ≤ (j : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hnR.le
      exact mul_le_mul hj4
        (pow_le_pow_left₀ (incompleteBeta_nonneg d (by positivity) hbn_le hj_le1)
          (le_trans (incompleteBeta_anti_left hd1 le_rfl (by positivity) (le_trans hbn_le hj_le1)
            ⟨by positivity, hj_le1⟩)
            (incompleteBeta_mono_right hd1 ⟨le_rfl, zero_le_one⟩ (by positivity) hj_le1 le_rfl)) 2)
        (sq_nonneg _) (by norm_num)
    have hcard : ((Finset.Icc (n - lambdaCutoff α n + 1) (n - 1)).card : ℝ) ≤
        (lambdaCutoff α n : ℝ) := by
      rw [Nat.card_Icc]
      exact_mod_cast (show n - 1 + 1 - (n - lambdaCutoff α n + 1) ≤ lambdaCutoff α n by omega)
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_tail) (by positivity)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity))
      (by positivity)).trans_eq (by ring)
  rw [show Finset.Icc (κ n) (n - 1) =
      Finset.Icc (κ n) (n - lambdaCutoff α n) ∪ Finset.Icc (n - lambdaCutoff α n + 1) (n - 1) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun j h₁ h₂ ↦ by
      rw [Finset.mem_Icc] at h₁ h₂; omega), mul_add]
  linarith only [htail]

/-- Upper sandwich bound for $n^{-(1 - 2/d)} \sum_{k = \lambda_n}^{m_n} \mathbb{E} V_{n,k}$. -/
theorem varianceProxy_sandwich_upper {d α : ℝ} {κ : ℕ → ℕ}
    (hd1 : 1 < d) (hα0 : 0 < α) {n : ℕ}
    (hκn1 : 1 ≤ κ n) (hκn_q : (κ n : ℝ) / (n : ℝ) < 1 / 4)
    (hlam_q : (lambdaCutoff α n : ℝ) / (n : ℝ) < 1 / 4) (hn16 : 16 ≤ n) :
    (∑ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
        ∫ ω, varianceProxy d (κ n) k ω ∂expResampleMeasure n) / (n : ℝ) ^ (1 - 2 / d) ≤
      (1 + (1 : ℝ) / (κ n : ℝ)) ^ 4 * (1 / d ^ 2) *
        ((1 / (n : ℝ)) * ∑ j ∈ Finset.Icc (κ n + 2) n,
          ((j : ℝ) / (n : ℝ)) ^ (-4 : ℝ) * (incompleteBeta d 0 ((j : ℝ) / (n : ℝ))) ^ 2) := by
  have hd_pos : 0 < d := by linarith only [hd1]
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hκR : (0 : ℝ) < (κ n : ℝ) := Nat.cast_pos.mpr hκn1
  have hlam_ge2 : 2 ≤ lambdaCutoff α n := two_le_lambdaCutoff hα0 hn16
  have hsum_lt_n : lambdaCutoff α n + κ n < n := Nat.cast_lt.mp
    (show ((lambdaCutoff α n + κ n : ℕ) : ℝ) < (n : ℝ) by
      push_cast; linarith only [(div_lt_iff₀ hnR).mp hlam_q, (div_lt_iff₀ hnR).mp hκn_q])
  have hterm_le : ∀ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
      (∫ ω, varianceProxy d (κ n) k ω ∂expResampleMeasure n) / (n : ℝ) ^ (1 - 2 / d) ≤
        (1 + (1 : ℝ) / (κ n : ℝ)) ^ 4 * (1 / d ^ 2) *
          ((1 / (n : ℝ)) * (((n - k + 2 : ℕ) : ℝ) / (n : ℝ)) ^ (-4 : ℝ) *
            (incompleteBeta d 0 (((n - k + 2 : ℕ) : ℝ) / (n : ℝ))) ^ 2) := by
    intro k hk; rw [Finset.mem_Icc] at hk
    have hkm : k ≤ n - κ n := by simpa only [bulkCutoff_def] using hk.2
    rw [integral_varianceProxy d (by omega) (by omega)]
    have hsq_le := pow_le_pow_left₀ (xiSum_nonneg _ _ _ _)
      (xiSum_le_incompleteBeta hd1 hκn1 (le_trans hlam_ge2 hk.1) hk.2) 2
    set j := n - k + 2
    have hj1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrat4 : ((j : ℝ) / ((j - 1 : ℕ) : ℝ)) ^ 4 ≤ (1 + (1 : ℝ) / (κ n : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by
        rw [show (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (show j = j - 1 + 1 by omega),
          add_div, div_self hj1_pos.ne']
        linarith only [one_div_le_one_div_of_le hκR
          (Nat.cast_le.mpr (by omega : κ n ≤ j - 1))]) 4
    rw [show n - k + 1 = j - 1 by omega]
    refine le_trans (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right hsq_le (by positivity)) (Real.rpow_nonneg hnR.le _)) ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrat4 (by positivity))
      (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
        (sq_nonneg _))).trans_eq' ?_
    rw [mul_pow, mul_div_right_comm, mul_div_right_comm _ _ ((n : ℝ) ^ (1 - 2 / d)),
      rpow_variance_alg d n j (j - 1) hd_pos.ne' (by omega) (by omega) (by omega)]; ring
  rw [Finset.sum_div]; refine le_trans (Finset.sum_le_sum hterm_le) ?_
  rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hreindex : ∑ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
        ((1 / (n : ℝ)) * (((n - k + 2 : ℕ) : ℝ) / (n : ℝ)) ^ (-4 : ℝ) *
          (incompleteBeta d 0 (((n - k + 2 : ℕ) : ℝ) / (n : ℝ))) ^ 2) =
      (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc (κ n + 2) (n - lambdaCutoff α n + 2),
        ((j : ℝ) / (n : ℝ)) ^ (-4 : ℝ) * (incompleteBeta d 0 ((j : ℝ) / (n : ℝ))) ^ 2 := by
    rw [bulkCutoff_def, Finset.mul_sum]
    have hcongr :
        ∑ k ∈ Finset.Icc (lambdaCutoff α n) (n - κ n),
          (1 / (n : ℝ)) * ((((n - k + 2 : ℕ) : ℝ) / (n : ℝ)) ^ (-4 : ℝ) *
            (incompleteBeta d 0 (((n - k + 2 : ℕ) : ℝ) / (n : ℝ))) ^ 2) =
        ∑ k ∈ Finset.Icc (lambdaCutoff α n) (n - κ n),
          (1 / (n : ℝ)) * ((((n + 2 - k : ℕ) : ℝ) / (n : ℝ)) ^ (-4 : ℝ) *
            (incompleteBeta d 0 (((n + 2 - k : ℕ) : ℝ) / (n : ℝ))) ^ 2) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; rw [show n - k + 2 = n + 2 - k by omega]
    have h := sum_Icc_reflect (fun j ↦ (1 / (n : ℝ)) * (((j : ℝ) / (n : ℝ)) ^ (-4 : ℝ) *
      (incompleteBeta d 0 ((j : ℝ) / (n : ℝ))) ^ 2)) (by omega : lambdaCutoff α n ≤ n + 2)
      (by omega : n - κ n ≤ n + 2)
    rw [show n + 2 - (n - κ n) = κ n + 2 by omega,
      show n + 2 - lambdaCutoff α n = n - lambdaCutoff α n + 2 by omega] at h
    simp only [mul_assoc]; exact hcongr.trans h
  rw [hreindex]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
      fun _ _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)) (by positivity)

/-- Bulk variance proxy limit (Lemma 4.7): for $d > 2$, $0 < \alpha < 1/2$, and
$\kappa_n \to \infty$ with $\kappa_n / n \to 0$,
$n^{-(1 - 2/d)} \sum_{k = \lambda_n}^{m_n} \mathbb{E} V_{n,k} \to \gamma(d)$. -/
theorem tendsto_sum_integral_varianceProxy {d α : ℝ} {κ : ℕ → ℕ} (hd : 2 < d)
    (hα0 : 0 < α) (hα : α < 1 / 2)
    (hκ_top : Tendsto (fun n ↦ (κ n : ℝ)) atTop atTop)
    (hκ_div : Tendsto (fun n ↦ (κ n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
        (∑ k ∈ Finset.Icc (lambdaCutoff α n) (bulkCutoff n (κ n)),
            ∫ ω, varianceProxy d (κ n) k ω ∂expResampleMeasure n) /
          (n : ℝ) ^ (1 - 2 / d))
      atTop (𝓝 (gammaConst d)) := by
  have hd1 : 1 < d := by linarith only [hd]
  have hd_pos : 0 < d := by linarith only [hd]
  have hκ1 : ∀ᶠ n : ℕ in atTop, 1 ≤ κ n :=
    (hκ_top.eventually_ge_atTop 1).mono fun _ hn ↦ Nat.one_le_cast.mp hn
  have hlam_div := tendsto_lambdaCutoff_div_nat hα
  have hκ_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (κ n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hκ_top
  set S_zero : ℕ → ℝ := fun n ↦ (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc (κ n + 2) n,
    ((j : ℝ) / (n : ℝ)) ^ (-4 : ℝ) * (incompleteBeta d 0 ((j : ℝ) / (n : ℝ))) ^ 2
  set S_shift : ℕ → ℝ := fun n ↦ (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc (κ n) (n - 1),
    ((j : ℝ) / (n : ℝ)) ^ (-4 : ℝ) *
      (incompleteBeta d (((κ n - 1 : ℕ) : ℝ) / (n : ℝ)) ((j : ℝ) / (n : ℝ))) ^ 2
  set U : ℕ → ℝ := fun n ↦ (1 + (1 : ℝ) / (κ n : ℝ)) ^ 4 * (1 / d ^ 2) * S_zero n
  set L : ℕ → ℝ := fun n ↦ (1 / (1 + (1 : ℝ) / (κ n : ℝ))) ^ 4 * (1 / d ^ 2) *
    (S_shift n - ((lambdaCutoff α n : ℝ) / (n : ℝ)) * (16 * (incompleteBeta d 0 1) ^ 2))
  have hU_lim : Tendsto U atTop (𝓝 (gammaConst d)) := by
    have h1 : Tendsto (fun n ↦ (1 + (1 : ℝ) / (κ n : ℝ)) ^ 4 * (1 / d ^ 2)) atTop (𝓝 (1 / d ^ 2)) :=
      by simpa only [add_zero, one_pow, one_mul] using
        (((tendsto_const_nhds (x := (1 : ℝ))).add hκ_inv).pow 4).mul_const (1 / d ^ 2)
    have h2 := h1.mul (tendsto_riemannSum_incompleteBeta_zero hd hκ1 hκ_div)
    rwa [← mul_assoc, one_div_mul_cancel (pow_ne_zero 2 hd_pos.ne'), one_mul] at h2
  have hL_lim : Tendsto L atTop (𝓝 (gammaConst d)) := by
    have h1 : Tendsto (fun n ↦ (1 / (1 + (1 : ℝ) / (κ n : ℝ))) ^ 4 * (1 / d ^ 2)) atTop
        (𝓝 (1 / d ^ 2)) := by
      have h0 : Tendsto (fun n ↦ (1 + (1 : ℝ) / (κ n : ℝ))⁻¹ ^ 4 * (1 / d ^ 2)) atTop
          (𝓝 (1 / d ^ 2)) := by
        simpa only [add_zero, inv_one, one_pow, one_mul] using
          ((((tendsto_const_nhds (x := (1 : ℝ))).add hκ_inv).inv₀
            (by norm_num)).pow 4).mul_const (1 / d ^ 2)
      exact h0.congr fun n ↦ by simp only [one_div]
    have h2 := (tendsto_riemannSum_incompleteBeta_shifted hd hκ1 hκ_div).sub
      (by simpa only [zero_mul] using hlam_div.mul_const (16 * (incompleteBeta d 0 1) ^ 2))
    have h3 := h1.mul h2
    rwa [sub_zero, ← mul_assoc, one_div_mul_cancel (pow_ne_zero 2 hd_pos.ne'), one_mul] at h3
  have hev := hκ1.and ((hκ_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
    ((hlam_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
      (eventually_ge_atTop 16)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL_lim hU_lim ?_ ?_
  · filter_upwards [hev] with n ⟨hκn1, hκn_q, hlam_q, hn16⟩
    exact varianceProxy_sandwich_lower hd1 hα0 hκn1 hκn_q hlam_q hn16
  · filter_upwards [hev] with n ⟨hκn1, hκn_q, hlam_q, hn16⟩
    exact varianceProxy_sandwich_upper hd1 hα0 hκn1 hκn_q hlam_q hn16

end Papers.arxiv_2510_22701
