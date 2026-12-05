module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajime Sato, Nagi Suzuki, Shingo Takeuchi,
   "Properties of generalized Jacobi elliptic functions with three parameters",
   arXiv:2510.11443, https://arxiv.org/abs/2510.11443. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11443.EllipticFunctions

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.BetaEuler
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Generalized Three-Parameter Legendre-Type Relation

Formalization of Section 5 (`sec:legendre`) of Sato, Suzuki, and Takeuchi (`arXiv:2510.11443`),
establishing the three-parameter Legendre-type relation for $K_{p,q,r}(k)$ and $E_{p,q,r}(k)$
via Wronskian analysis of the associated second-order linear ODE.

## Main declarations

* `compModulus`, `KPQRComp`, `EPQRComp`, `legendreAlpha`, `legendreExpr`, `wronskian`:
  complementary modulus $k'_{q,r} = (1 - k^r)^{1/q}$, complementary integrals
  $K'_{p,q,r}, E'_{p,q,r}$, parameter $\alpha = 1/q + 1/r - 1/p$, combination $L(k)$,
  and Wronskian $W(f, g; k)$.
* `hasDerivAt_KPQR`, `hasDerivAt_EPQR`, `hasDerivAt_KPQRComp`, `hasDerivAt_EPQRComp`:
  modulus derivatives (Lemma 5.1, Eqs. `(5.1)`–`(5.4)`).
* `legendreY₁`, `legendreY₂`, `legendreY₁_ode`, `legendreY₂_ode`:
  fundamental solutions $y_1, y_2$ and their second-order ODE (Lemma 5.2, Eq. `(5.5)`).
* `wronskian_legendreY₁_legendreY₂_eq_const_div`, `wronskian_legendreY₁_legendreY₂_eq_legendreExpr`:
  Wronskian representations (Lemmas 5.3 and 5.4, Eqs. `(5.6)`–`(5.7)`).
* `legendre_relation_three_param`, `legendreExpr_pos`, `legendreExpr_ne_zero`,
  `legendre_y1_y2_linearDependent_iff`: three-parameter Legendre-type relation and linear
  dependence criterion (Theorem 5.5, Eq. `(5.8)`).
* `legendre_relation_two_param`, `legendre_relation_one_param`, `legendre_relation_classical`,
  `legendreZ₁`, `legendreZ₂`, `wronskian_legendreZ₁_legendreZ₂`, `normalizedWronskian_const`,
  `wronskian_legendreZ₁_legendreZ₂_ne_tex`, `remark5_9_literal_disproof`:
  two-parameter, one-parameter, and classical ($p = 2$) specializations (Corollaries 5.7–5.8,
  Eqs. `(5.9)`, `(1.4)`), normalized Wronskian constancy (Remark 5.9), and Case-1 disproofs.

## Formalization Notes

* Remark 5.9 (`arxiv_2024jacobi3para.tex:1434`, `arXiv:2510.11443`): writes
  $W(z_1, z_2; k) = -\alpha L(k)$, omitting the factor $q$. The true identity is
  $W(z_1, z_2; k) = -\alpha q L(k)$ (`wronskian_legendreZ₁_legendreZ₂`), and the unscaled formula
  is refuted in `wronskian_legendreZ₁_legendreZ₂_ne_tex` and `remark5_9_literal_disproof`. See
  `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_11443

open Filter Finset MeasureTheory Polynomial Set
open scoped Nat Real Topology

/-! ### 1. Complementary Moduli, Legendre Expression, and Wronskian -/

/-- Complementary modulus $k'_{q,r} = (1 - k^r)^{1/q}$. With $q$ and $r$ swapped,
$k'_{r,q} = (1 - k^q)^{1/r}$. -/
def compModulus (q r k : ℝ) : ℝ := (1 - k ^ r) ^ (1 / q)

theorem compModulus_def (q r k : ℝ) : compModulus q r k = (1 - k ^ r) ^ (1 / q) := rfl

private lemma rpow_mul_sub_one (a : ℝ) {x : ℝ} (hx : x ≠ 0) : x * x ^ (a - 1) = x ^ a := by
  rw [mul_comm, ← Real.rpow_add_one hx]; congr 1; ring

private lemma rpow_mul_sub_two (a : ℝ) {x : ℝ} (hx : x ≠ 0) : x * x ^ (a - 2) = x ^ (a - 1) := by
  rw [mul_comm, ← Real.rpow_add_one hx]; congr 1; ring

private lemma rpow_lt_one_Ico {k q : ℝ} (hq : 0 < q) (hk : k ∈ Set.Ico 0 1) : k ^ q < 1 := by
  rcases eq_or_lt_of_le hk.1 with rfl | hpos
  · simp [Real.zero_rpow hq.ne']
  · simpa using Real.rpow_lt_rpow hpos.le hk.2 hq

private lemma rpow_pos_Ioo {k q : ℝ} (hk : k ∈ Set.Ioo 0 1) : 0 < k ^ q :=
  Real.rpow_pos_of_pos hk.1 q

private lemma rpow_lt_one_Ioo {k q : ℝ} (hq : 0 < q) (hk : k ∈ Set.Ioo 0 1) : k ^ q < 1 :=
  rpow_lt_one_Ico hq (Set.Ioo_subset_Ico_self hk)

private lemma rpow_abs_lt_one {k q : ℝ} (hq : 0 < q) (hk : k ∈ Set.Ioo 0 1) : |k ^ q| < 1 := by
  rw [abs_of_pos (rpow_pos_Ioo hk)]; exact rpow_lt_one_Ioo hq hk

private lemma pos_add_nat_ne_zero {x : ℝ} (hx : 0 < x) (n : ℕ) : x + n ≠ 0 := by positivity

theorem compModulus_pos {q r k : ℝ} (hq : 0 < q) (hk : k ∈ Set.Ico 0 1) :
    0 < compModulus r q k :=
  Real.rpow_pos_of_pos (sub_pos.mpr (rpow_lt_one_Ico hq hk)) _

theorem compModulus_lt_one {q r k : ℝ} (hq : 0 < q) (hr : 0 < r) (hk : k ∈ Set.Ioo 0 1) :
    compModulus r q k < 1 := by
  rw [compModulus_def]
  have h1 : 0 ≤ 1 - k ^ q := (sub_pos.mpr (rpow_lt_one_Ioo hq hk)).le
  have hlt : 1 - k ^ q < 1 := by linarith [rpow_pos_Ioo (q := q) hk]
  simpa using Real.rpow_lt_rpow h1 hlt (one_div_pos.mpr hr)

theorem compModulus_mem_Ioo {q r k : ℝ} (hq : 0 < q) (hr : 0 < r) (hk : k ∈ Set.Ioo 0 1) :
    compModulus r q k ∈ Set.Ioo 0 1 :=
  ⟨compModulus_pos hq (Set.Ioo_subset_Ico_self hk), compModulus_lt_one hq hr hk⟩

theorem compModulus_rpow {q r k : ℝ} (hq : 0 < q) (hr : r ≠ 0) (hk : k ∈ Set.Ico 0 1) :
    (compModulus r q k) ^ r = 1 - k ^ q := by
  rw [compModulus_def, ← Real.rpow_mul (sub_pos.mpr (rpow_lt_one_Ico hq hk)).le,
    one_div_mul_cancel hr, Real.rpow_one]

theorem compModulus_compModulus {q r k : ℝ} (hq : 0 < q) (hr : 0 < r) (hk : k ∈ Set.Ico 0 1) :
    compModulus q r (compModulus r q k) = k := by
  rw [compModulus_def, compModulus_rpow hq hr.ne' hk, sub_sub_cancel,
    ← Real.rpow_mul hk.1, mul_one_div_cancel hq.ne', Real.rpow_one]

theorem hasDerivAt_compModulus {q r k : ℝ} (hq : 0 < q) (hr : 0 < r) (hk : k ∈ Set.Ioo 0 1) :
    HasDerivAt (compModulus r q)
      (-(q * k ^ (q - 1) / (r * (compModulus r q k) ^ (r - 1)))) k := by
  have hk'0 := compModulus_pos (r := r) hq (Set.Ioo_subset_Ico_self hk)
  have hsub := sub_pos.mpr (rpow_lt_one_Ioo hq hk)
  refine ((((hasDerivAt_id k).rpow_const (p := q) (Or.inl hk.1.ne')).const_sub 1).rpow_const
    (p := 1 / r) (Or.inl hsub.ne')).congr_deriv ?_
  have hpow : (1 - k ^ q) ^ ((1 - r) / r) * (compModulus r q k) ^ (r - 1) = 1 := by
    rw [compModulus_def, ← Real.rpow_mul hsub.le, ← Real.rpow_add hsub,
      show (1 - r) / r + (1 / r) * (r - 1) = 0 by field_simp [hr.ne']; ring, Real.rpow_zero]
  have hne : (compModulus r q k) ^ (r - 1) ≠ 0 := (Real.rpow_pos_of_pos hk'0 _).ne'
  simp only [id_eq]; field_simp [hr.ne', hne]
  simp only [mul_assoc, hpow]; ring

/-- Complementary complete $(p,q,r)$-elliptic integral of the first kind
$K'_{p,q,r}(k) = K_{p,q,r}(k'_{q,r})$. -/
def KPQRComp (p q r k : ℝ) : ℝ := KPQR p q r (compModulus q r k)

theorem KPQRComp_def (p q r k : ℝ) : KPQRComp p q r k = KPQR p q r (compModulus q r k) := rfl

/-- Complementary complete $(p,q,r)$-elliptic integral of the second kind
$E'_{p,q,r}(k) = E_{p,q,r}(k'_{q,r})$. -/
def EPQRComp (p q r k : ℝ) : ℝ := EPQR p q r (compModulus q r k)

theorem EPQRComp_def (p q r k : ℝ) : EPQRComp p q r k = EPQR p q r (compModulus q r k) := rfl

/-- The parameter combination $\alpha = \frac{1}{q} + \frac{1}{r} - \frac{1}{p}$. -/
def legendreAlpha (p q r : ℝ) : ℝ := 1 / q + 1 / r - 1 / p

theorem legendreAlpha_def (p q r : ℝ) : legendreAlpha p q r = 1 / q + 1 / r - 1 / p := rfl

theorem legendreAlpha_swap (p q r : ℝ) : legendreAlpha p r q = legendreAlpha p q r := by
  rw [legendreAlpha_def, legendreAlpha_def]; ring

theorem legendreAlpha_eq_sub {p q r : ℝ} (hp : p ≠ 0) (hr : r ≠ 0) :
    legendreAlpha p q r = (1 / conjExp p + 1 / q) - 1 / conjExp r := by
  rw [legendreAlpha_def, ← one_sub_one_div_eq_one_div_conjExp hp,
    ← one_sub_one_div_eq_one_div_conjExp hr]; ring

/-- The Legendre combination
$L(k) = E_{p,q,r}(k) K'_{p,r,q}(k) + K_{p,q,r}(k) E'_{p,r,q}(k) - K_{p,q,r}(k) K'_{p,r,q}(k)$. -/
def legendreExpr (p q r k : ℝ) : ℝ :=
  EPQR p q r k * KPQRComp p r q k + KPQR p q r k * EPQRComp p r q k -
    KPQR p q r k * KPQRComp p r q k

theorem legendreExpr_def (p q r k : ℝ) :
    legendreExpr p q r k =
      EPQR p q r k * KPQRComp p r q k + KPQR p q r k * EPQRComp p r q k -
        KPQR p q r k * KPQRComp p r q k := rfl

/-- Wronskian $W(f, g; k) = f(k) g'(k) - f'(k) g(k)$. -/
def wronskian (f g : ℝ → ℝ) (k : ℝ) : ℝ := f k * deriv g k - deriv f k * g k

theorem wronskian_def (f g : ℝ → ℝ) (k : ℝ) :
    wronskian f g k = f k * deriv g k - deriv f k * g k := rfl

private lemma wronskian_mul_left {u f g : ℝ → ℝ} {k u' f' g' : ℝ}
    (hu : HasDerivAt u u' k) (hf : HasDerivAt f f' k) (hg : HasDerivAt g g' k) :
    wronskian (u * f) (u * g) k = u k ^ 2 * wronskian f g k := by
  rw [wronskian_def, wronskian_def, (hu.mul hf).deriv, (hu.mul hg).deriv, hf.deriv, hg.deriv]
  dsimp only [Pi.mul_apply]; ring

private lemma hasDerivAt_rpow_mul_compModulus {q r α β k : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hk : k ∈ Set.Ioo 0 1) :
    HasDerivAt (fun t : ℝ ↦ t ^ α * (compModulus r q t) ^ β)
      (α * k ^ (α - 1) * (compModulus r q k) ^ β +
        k ^ α * (β * (compModulus r q k) ^ (β - 1) *
          (-(q * k ^ (q - 1) / (r * (compModulus r q k) ^ (r - 1)))))) k := by
  have hk'0 := compModulus_pos (r := r) hq (Set.Ioo_subset_Ico_self hk)
  refine (((hasDerivAt_id k).rpow_const (p := α) (Or.inl hk.1.ne')).mul
    ((hasDerivAt_compModulus hq hr hk).rpow_const (p := β) (Or.inl hk'0.ne'))).congr_deriv ?_
  simp only [id_eq]; ring

/-! ### 2. Hypergeometric Representations and Modulus Derivatives (Lemma 5.1) -/

private lemma integral_rpow_mul_one_sub_rpow_eq_piPQ_mul_hypergeometric
    {p q : ℝ} (b : ℝ) (hp : 1 < p) (hq : 0 < q) {k : ℝ} (hk : k ∈ Set.Ico 0 1) :
    ∫ t in (0 : ℝ)..1, (1 - t ^ q) ^ (-(1 / p)) * (1 - k ^ q * t ^ q) ^ (-b) =
      (piPQ p q / 2) *
        ordinaryHypergeometric (1 / q) b (1 / conjExp p + 1 / q) (k ^ q) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have ha : 0 < 1 / q := one_div_pos.mpr hq
  have hp_conj : 0 < 1 / conjExp p := one_div_pos.mpr (conjExp_pos hp)
  have hx : |k ^ q| < 1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg hk.1 q)]; exact rpow_lt_one_Ico hq hk
  have hsub : (∫ t in (0 : ℝ)..1, (1 - t ^ q) ^ (-(1 / p)) * (1 - k ^ q * t ^ q) ^ (-b)) =
      (1 / q) * ∫ u in (0 : ℝ)..1, u ^ (1 / q - 1) *
        (1 - u) ^ ((1 / conjExp p + 1 / q) - 1 / q - 1) * (1 - u * k ^ q) ^ (-b) := by
    have himg : (fun u : ℝ ↦ u ^ (1 / q)) '' Set.Ioo 0 1 = Set.Ioo 0 1 := by
      ext t; simp only [mem_image, Set.mem_Ioo]; constructor
      · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
        exact ⟨Real.rpow_pos_of_pos hu0 _, by simpa using Real.rpow_lt_rpow hu0.le hu1 ha⟩
      · rintro ⟨ht0, ht1⟩
        refine ⟨t ^ q, ⟨Real.rpow_pos_of_pos ht0 _, by simpa using Real.rpow_lt_rpow ht0.le ht1 hq⟩,
          ?_⟩
        rw [← Real.rpow_mul ht0.le, mul_one_div_cancel hq.ne', Real.rpow_one]
    have hinj : Set.InjOn (fun u : ℝ ↦ u ^ (1 / q)) (Set.Ioo 0 1) := by
      intro u₁ hu₁ u₂ hu₂ h_eq
      have h := congrArg (fun x : ℝ ↦ x ^ q) h_eq; dsimp only at h
      rwa [← Real.rpow_mul hu₁.1.le, ← Real.rpow_mul hu₂.1.le,
        one_div_mul_cancel hq.ne', Real.rpow_one, Real.rpow_one] at h
    have hch := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun u hu ↦ ((hasDerivAt_id u).rpow_const (p := 1 / q) (Or.inl hu.1.ne')).hasDerivWithinAt)
      hinj (fun t : ℝ ↦ (1 - t ^ q) ^ (-(1 / p)) * (1 - k ^ q * t ^ q) ^ (-b))
    dsimp only [id_eq] at hch; rw [himg] at hch
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, hch, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hpow : (u ^ (1 / q)) ^ q = u := by
      rw [← Real.rpow_mul hu.1.le, one_div_mul_cancel hq.ne', Real.rpow_one]
    have hexp : (1 / conjExp p + 1 / q) - 1 / q - 1 = -(1 / p) := by
      linarith [one_sub_one_div_eq_one_div_conjExp hp0.ne']
    have habs : |1 * (1 / q) * u ^ (1 / q - 1)| = (1 / q) * u ^ (1 / q - 1) := by
      rw [one_mul]; exact abs_of_pos (mul_pos ha (Real.rpow_pos_of_pos hu.1 _))
    rw [smul_eq_mul, habs, hpow, hexp, mul_comm u (k ^ q)]; ring
  rw [hsub, Real.ordinaryHypergeometric_eq_euler_integral b ha (by linarith) hx, piPQ_eq_beta hp hq,
    ProbabilityTheory.beta_comm (1 / conjExp p) (1 / q), ProbabilityTheory.beta]
  have hgam_comm : Real.Gamma (1 / q + 1 / conjExp p) = Real.Gamma (1 / conjExp p + 1 / q) := by
    rw [add_comm]
  have hcancel : 2 / q * (Real.Gamma (1 / q) * Real.Gamma (1 / conjExp p) /
      Real.Gamma (1 / q + 1 / conjExp p)) / 2 *
      (Real.Gamma (1 / conjExp p + 1 / q) /
        (Real.Gamma (1 / q) * Real.Gamma (1 / conjExp p))) = 1 / q := by
    rw [hgam_comm]
    field_simp [hq.ne', (Real.Gamma_pos_of_pos ha).ne', (Real.Gamma_pos_of_pos hp_conj).ne',
      (Real.Gamma_pos_of_pos (add_pos hp_conj ha)).ne']
    have hgam_pos : Real.Gamma ((q / conjExp p + 1) / q) ≠ 0 := by
      rw [show (q / conjExp p + 1) / q = 1 / conjExp p + 1 / q by field_simp [hq.ne']]
      exact (Real.Gamma_pos_of_pos (add_pos hp_conj ha)).ne'
    exact div_self hgam_pos
  rw [show (1 / conjExp p + 1 / q) - 1 / q = 1 / conjExp p by ring,
    ← mul_assoc (2 / q * _ / 2), hcancel]
  congr 1; exact intervalIntegral.integral_congr fun u _ ↦ by
    congr 2; ring

private theorem KPQR_eq_hypergeometric {p q r k : ℝ} (hp : 1 < p) (hq : 0 < q) (hr : 1 < r)
    (hk : k ∈ Set.Ico 0 1) :
    KPQR p q r k =
      (piPQ p q / 2) *
        ordinaryHypergeometric (1 / q) (1 / conjExp r) (1 / conjExp p + 1 / q) (k ^ q) := by
  rw [KPQR_def, one_sub_one_div_eq_one_div_conjExp (zero_lt_one.trans hr).ne']
  exact integral_rpow_mul_one_sub_rpow_eq_piPQ_mul_hypergeometric (1 / conjExp r) hp hq hk

private theorem EPQR_eq_hypergeometric {p q r k : ℝ} (hp : 1 < p) (hq : 0 < q) (_hr : 1 < r)
    (hk : k ∈ Set.Ico 0 1) :
    EPQR p q r k =
      (piPQ p q / 2) *
        ordinaryHypergeometric (1 / q) (-(1 / r)) (1 / conjExp p + 1 / q) (k ^ q) := by
  have h := integral_rpow_mul_one_sub_rpow_eq_piPQ_mul_hypergeometric (-(1 / r)) hp hq hk
  rw [neg_neg] at h; rw [EPQR_def, ← h]
  exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _

private lemma hasSum_mul_pow_shift₁ (g : ℕ → ℝ) (z S : ℝ)
    (hg : HasSum (fun m : ℕ ↦ g m * z ^ m) S) :
    HasSum (fun n : ℕ ↦ if n = 0 then 0 else g (n - 1) * z ^ n) (z * S) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [range_one, sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
    Nat.add_sub_cancel]
  exact (hg.mul_left z).congr_fun fun m ↦ by rw [pow_succ]; ring

private lemma ordinaryHypergeometric_contiguous_deriv (a b : ℝ) {c z : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hz : |z| < 1) :
    (1 - z) * z * deriv (ordinaryHypergeometric a b c) z =
      (a * z - (c - b)) * ordinaryHypergeometric a b c z +
        (c - b) * ordinaryHypergeometric a (b - 1) c z := by
  have hz_norm : ‖z‖ < 1 := by rwa [Real.norm_eq_abs]
  let d : ℕ → ℝ := ordinaryHypergeometricCoefficient a b c
  let d' : ℕ → ℝ := ordinaryHypergeometricCoefficient a (b - 1) c
  have hf0 := hasSum_ordinaryHypergeometric a b c hz_norm
  have hf1 : HasSum (fun n : ℕ ↦ (n : ℝ) * d n * z ^ n)
      (z * deriv (ordinaryHypergeometric a b c) z) := by
    rw [deriv_ordinaryHypergeometric a b hc hz_norm, ← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    refine (((hasSum_ordinaryHypergeometric (a + 1) (b + 1) (c + 1) hz_norm).mul_left
      (a * b / c)).mul_left z).congr_fun fun m ↦ ?_
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    simp only [d, ordinaryHypergeometricCoefficient, ascPochhammer_succ_left, eval_mul, eval_X,
      Nat.factorial_succ, Nat.cast_add, Nat.cast_one, Nat.cast_mul, pow_succ]
    rw [eval_comp, eval_comp, eval_comp]
    simp only [eval_add, eval_X, eval_one]; field_simp [by simpa using hc 0, hm1]
  have hu := (hf1.sub (hasSum_mul_pow_shift₁ (fun m : ℕ ↦ (m : ℝ) * d m) z _ hf1)).unique
    (((((hasSum_mul_pow_shift₁ d z _ hf0).mul_left a).sub (hf0.mul_left (c - b))).add
      ((hasSum_ordinaryHypergeometric a (b - 1) c hz_norm).mul_left (c - b))).congr_fun
      fun n ↦ ?_)
  · linear_combination hu
  · cases n with
    | zero => simp [d, ordinaryHypergeometricCoefficient]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hcm : c + (m : ℝ) ≠ 0 := hc m
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have hb_sub : (ascPochhammer ℝ (m + 1)).eval (b - 1) =
          (b - 1) * (ascPochhammer ℝ m).eval b := by
        rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp]
        simp [eval_add, eval_X, eval_one, sub_add_cancel]
      have hd_step : d (m + 1) = (a + m) * (b + m) / ((c + m) * (m + 1)) * d m := by
        simp only [d, ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp [hcm, hm1]
      have hd'_step : d' (m + 1) = (a + m) * (b - 1) / ((c + m) * (m + 1)) * d m := by
        simp only [d, d', ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, hb_sub,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; field_simp [hcm, hm1]
      change ((m : ℝ) + 1) * d (m + 1) * z ^ (m + 1) - (m : ℝ) * d m * z ^ (m + 1) =
        a * (d m * z ^ (m + 1)) - (c - b) * (d (m + 1) * z ^ (m + 1)) +
          (c - b) * (d' (m + 1) * z ^ (m + 1))
      rw [hd_step, hd'_step]; field_simp [hcm, hm1]; ring

private lemma hasDerivAt_piPQ_hypergeometric {p q b k : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hk : k ∈ Set.Ioo 0 1) :
    let c := 1 / conjExp p + 1 / q
    HasDerivAt (fun t ↦ (piPQ p q / 2) * ordinaryHypergeometric (1 / q) b c (t ^ q))
      ((piPQ p q / 2) *
        (deriv (ordinaryHypergeometric (1 / q) b c) (k ^ q) * (q * k ^ (q - 1)))) k := by
  dsimp only
  have hc := pos_add_nat_ne_zero (add_pos (one_div_pos.mpr (conjExp_pos hp)) (one_div_pos.mpr hq))
  have hkq_norm : ‖k ^ q‖ < 1 := by rw [Real.norm_eq_abs]; exact rpow_abs_lt_one hq hk
  have hd_f := (hasDerivAt_ordinaryHypergeometric (1 / q) b hc hkq_norm).congr_deriv
    (hasDerivAt_ordinaryHypergeometric (1 / q) b hc hkq_norm).deriv.symm
  refine ((hd_f.comp k ((hasDerivAt_id k).rpow_const (p := q) (Or.inl hk.1.ne'))).const_mul
    (piPQ p q / 2)).congr_deriv ?_
  simp only [id_eq]; ring

/-- Lemma 5.1, Eq. `\eqref{eq:dK}`: derivative of $K_{p,q,r}(k)$ on $(0, 1)$. -/
theorem hasDerivAt_KPQR {p q r k : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hk : k ∈ Set.Ioo 0 1) :
    HasDerivAt (KPQR p q r)
      ((-((legendreAlpha p q r) * q - k ^ q) * KPQR p q r k +
        legendreAlpha p q r * q * EPQR p q r k) /
        (k * (compModulus r q k) ^ r)) k := by
  have ⟨hp0, hq0, hr0⟩ : 0 < p ∧ 0 < q ∧ 0 < r := ⟨by linarith, by linarith, by linarith⟩
  set a : ℝ := 1 / q; set b : ℝ := 1 / conjExp r; set c : ℝ := 1 / conjExp p + 1 / q
  have hc := pos_add_nat_ne_zero (add_pos (one_div_pos.mpr (conjExp_pos hp)) (one_div_pos.mpr hq0))
  have hev : KPQR p q r =ᶠ[𝓝 k] fun t ↦ (piPQ p q / 2) * ordinaryHypergeometric a b c (t ^ q) := by
    filter_upwards [Ioo_mem_nhds hk.1 hk.2] with t ht
    exact KPQR_eq_hypergeometric hp hq0 hr (Set.Ioo_subset_Ico_self ht)
  refine ((hasDerivAt_piPQ_hypergeometric hp hq0 hk).congr_of_eventuallyEq hev).congr_deriv ?_
  have hb1 : b - 1 = -(1 / r) := by linarith [one_sub_one_div_eq_one_div_conjExp hr0.ne']
  have hK := KPQR_eq_hypergeometric hp hq0 hr (Set.Ioo_subset_Ico_self hk)
  have hE := EPQR_eq_hypergeometric hp hq0 hr (Set.Ioo_subset_Ico_self hk)
  rw [← hb1] at hE
  have hkr := compModulus_rpow hq0 hr0.ne' (Set.Ioo_subset_Ico_self hk)
  have hk'_ne : (compModulus r q k) ^ r ≠ 0 := by rw [hkr]; linarith [rpow_lt_one_Ioo hq0 hk]
  rw [eq_div_iff (mul_ne_zero hk.1.ne' hk'_ne), hkr]
  calc (piPQ p q / 2) * (deriv (ordinaryHypergeometric a b c) (k ^ q) * (q * k ^ (q - 1))) *
        (k * (1 - k ^ q))
      = q * (piPQ p q / 2) * ((1 - k ^ q) * (k * k ^ (q - 1)) *
          deriv (ordinaryHypergeometric a b c) (k ^ q)) := by ring
    _ = q * (piPQ p q / 2) * ((a * k ^ q - (c - b)) * ordinaryHypergeometric a b c (k ^ q) +
          (c - b) * ordinaryHypergeometric a (b - 1) c (k ^ q)) := by
        rw [rpow_mul_sub_one q hk.1.ne',
          ordinaryHypergeometric_contiguous_deriv a b hc (rpow_abs_lt_one hq0 hk)]
    _ = -((legendreAlpha p q r) * q - k ^ q) * KPQR p q r k +
          legendreAlpha p q r * q * EPQR p q r k := by
        change KPQR p q r k = (piPQ p q / 2) * ordinaryHypergeometric a b c (k ^ q) at hK
        change EPQR p q r k = (piPQ p q / 2) * ordinaryHypergeometric a (b - 1) c (k ^ q) at hE
        rw [hK, hE, (legendreAlpha_eq_sub hp0.ne' hr0.ne').symm]
        dsimp only [a]; field_simp [hq0.ne']; ring

/-- Lemma 5.1, Eq. `\eqref{eq:dE}`: derivative of $E_{p,q,r}(k)$ on $(0, 1)$. -/
theorem hasDerivAt_EPQR {p q r k : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hk : k ∈ Set.Ioo 0 1) :
    HasDerivAt (EPQR p q r) (q * (-KPQR p q r k + EPQR p q r k) / (r * k)) k := by
  have ⟨hq0, hr0⟩ : 0 < q ∧ 0 < r := ⟨by linarith, by linarith⟩
  set a : ℝ := 1 / q; set b : ℝ := -(1 / r); set c : ℝ := 1 / conjExp p + 1 / q
  have hc0 : c ≠ 0 := (add_pos (one_div_pos.mpr (conjExp_pos hp)) (one_div_pos.mpr hq0)).ne'
  have hc := pos_add_nat_ne_zero (add_pos (one_div_pos.mpr (conjExp_pos hp)) (one_div_pos.mpr hq0))
  have hkq_norm : ‖k ^ q‖ < 1 := by rw [Real.norm_eq_abs]; exact rpow_abs_lt_one hq0 hk
  have hev : EPQR p q r =ᶠ[𝓝 k] fun t ↦ (piPQ p q / 2) * ordinaryHypergeometric a b c (t ^ q) := by
    filter_upwards [Ioo_mem_nhds hk.1 hk.2] with t ht
    exact EPQR_eq_hypergeometric hp hq0 hr (Set.Ioo_subset_Ico_self ht)
  refine ((hasDerivAt_piPQ_hypergeometric hp hq0 hk).congr_of_eventuallyEq hev).congr_deriv ?_
  have hshift := ordinaryHypergeometric_sub_left_one (b + 1) a hc0 hkq_norm
  rw [add_sub_cancel_right, ordinaryHypergeometric_symm (b + 1) a c,
    ordinaryHypergeometric_symm b a c,
    ordinaryHypergeometric_symm (b + 1) (a + 1) (c + 1)] at hshift
  have hb1 : b + 1 = 1 / conjExp r := by linarith [one_sub_one_div_eq_one_div_conjExp hr0.ne']
  have hK := KPQR_eq_hypergeometric hp hq0 hr (Set.Ioo_subset_Ico_self hk)
  have hE := EPQR_eq_hypergeometric hp hq0 hr (Set.Ioo_subset_Ico_self hk)
  rw [← hb1] at hK; rw [(hasDerivAt_ordinaryHypergeometric a b hc hkq_norm).deriv,
    eq_div_iff (mul_ne_zero hr0.ne' hk.1.ne')]
  calc (piPQ p q / 2) * (a * b / c *
        ordinaryHypergeometric (a + 1) (b + 1) (c + 1) (k ^ q) * (q * k ^ (q - 1))) * (r * k)
      = -(q * (piPQ p q / 2) * (a * (k * k ^ (q - 1)) / c *
          ordinaryHypergeometric (a + 1) (b + 1) (c + 1) (k ^ q))) := by
        dsimp only [b]; field_simp [hr0.ne', hc0]
    _ = q * (-KPQR p q r k + EPQR p q r k) := by
        change KPQR p q r k = (piPQ p q / 2) * ordinaryHypergeometric a (b + 1) c (k ^ q) at hK
        change EPQR p q r k = (piPQ p q / 2) * ordinaryHypergeometric a b c (k ^ q) at hE
        rw [rpow_mul_sub_one q hk.1.ne', ← hshift, hK, hE]; ring

/-- Lemma 5.1, Eq. `\eqref{eq:dK'}`: derivative of $K'_{p,r,q}(k)$ on $(0, 1)$. -/
theorem hasDerivAt_KPQRComp {p q r k : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hk : k ∈ Set.Ioo 0 1) :
    HasDerivAt (KPQRComp p r q)
      (q * ((legendreAlpha p q r * r - (compModulus r q k) ^ r) * KPQRComp p r q k -
        legendreAlpha p q r * r * EPQRComp p r q k) /
        (r * k * (compModulus r q k) ^ r)) k := by
  have ⟨hq0, hr0⟩ : 0 < q ∧ 0 < r := ⟨by linarith, by linarith⟩
  have hk'_mem := compModulus_mem_Ioo hq0 hr0 hk
  refine ((hasDerivAt_KPQR hp hr hq hk'_mem).comp k
    (hasDerivAt_compModulus hq0 hr0 hk)).congr_deriv ?_
  have hkq : (compModulus q r (compModulus r q k)) ^ q = k ^ q := by
    rw [compModulus_compModulus hq0 hr0 (Set.Ioo_subset_Ico_self hk)]
  have hkr := compModulus_rpow hq0 hr0.ne' (Set.Ioo_subset_Ico_self hk)
  have h1kq : 1 - k ^ q ≠ 0 := (sub_pos.mpr (rpow_lt_one_Ioo hq0 hk)).ne'
  have hk'r_eq : compModulus r q k * compModulus r q k ^ (r - 1) = 1 - k ^ q := by
    rw [rpow_mul_sub_one r hk'_mem.1.ne', hkr]
  rw [← KPQRComp_def, ← EPQRComp_def, legendreAlpha_swap, hkq, hkr,
    mul_neg, div_mul_div_comm, ← neg_div, div_eq_div_iff
      (mul_ne_zero (mul_ne_zero hk'_mem.1.ne' (rpow_pos_Ioo hk).ne')
        (mul_ne_zero hr0.ne' (Real.rpow_pos_of_pos hk'_mem.1 _).ne'))
      (mul_ne_zero (mul_ne_zero hr0.ne' hk.1.ne') h1kq)]
  calc -((-(legendreAlpha p q r * r - (1 - k ^ q)) * KPQRComp p r q k +
          legendreAlpha p q r * r * EPQRComp p r q k) * (q * k ^ (q - 1))) *
        (r * k * (1 - k ^ q))
      = q * ((legendreAlpha p q r * r - (1 - k ^ q)) * KPQRComp p r q k -
          legendreAlpha p q r * r * EPQRComp p r q k) *
        (r * (compModulus r q k * compModulus r q k ^ (r - 1)) * (k * k ^ (q - 1))) := by
        rw [hk'r_eq]; ring
    _ = q * ((legendreAlpha p q r * r - (1 - k ^ q)) * KPQRComp p r q k -
          legendreAlpha p q r * r * EPQRComp p r q k) *
        (compModulus r q k * k ^ q * (r * compModulus r q k ^ (r - 1))) := by
        rw [rpow_mul_sub_one q hk.1.ne']; ring

/-- Lemma 5.1, Eq. `\eqref{eq:dE'}`: derivative of $E'_{p,r,q}(k)$ on $(0, 1)$. -/
theorem hasDerivAt_EPQRComp {p q r k : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hk : k ∈ Set.Ioo 0 1) :
    HasDerivAt (EPQRComp p r q)
      (k ^ (q - 1) * (KPQRComp p r q k - EPQRComp p r q k) / (compModulus r q k) ^ r) k := by
  have ⟨hq0, hr0⟩ : 0 < q ∧ 0 < r := ⟨by linarith, by linarith⟩
  have hk'_mem := compModulus_mem_Ioo hq0 hr0 hk
  refine ((hasDerivAt_EPQR hp hr hq hk'_mem).comp k
    (hasDerivAt_compModulus hq0 hr0 hk)).congr_deriv ?_
  rw [← KPQRComp_def, ← EPQRComp_def, mul_neg, div_mul_div_comm, ← neg_div, div_eq_div_iff
    (mul_ne_zero (mul_ne_zero hq0.ne' hk'_mem.1.ne')
      (mul_ne_zero hr0.ne' (Real.rpow_pos_of_pos hk'_mem.1 _).ne'))
    (Real.rpow_pos_of_pos hk'_mem.1 r).ne']
  calc -(r * (-KPQRComp p r q k + EPQRComp p r q k) * (q * k ^ (q - 1))) *
        compModulus r q k ^ r
      = k ^ (q - 1) * (KPQRComp p r q k - EPQRComp p r q k) *
        (q * r * (compModulus r q k * compModulus r q k ^ (r - 1))) := by
        rw [rpow_mul_sub_one r hk'_mem.1.ne']; ring
    _ = k ^ (q - 1) * (KPQRComp p r q k - EPQRComp p r q k) *
        (q * compModulus r q k * (r * compModulus r q k ^ (r - 1))) := by ring

/-! ### 3. Second-Order ODE and Wronskian Identities (Lemmas 5.2, 5.3, and 5.4) -/

/-- First fundamental solution $y_1(k) = K_{p,q,r}(k)$ on $(0, 1)$. -/
def legendreY₁ (p q r k : ℝ) : ℝ := KPQR p q r k

theorem legendreY₁_def (p q r k : ℝ) : legendreY₁ p q r k = KPQR p q r k := rfl

/-- Second fundamental solution $y_2(k) = k^{q/p - 1} (k')^{1 - r/p} K'_{p,r,q}(k)$ on $(0, 1)$. -/
def legendreY₂ (p q r k : ℝ) : ℝ :=
  k ^ (q / p - 1) * (compModulus r q k) ^ (1 - r / p) * KPQRComp p r q k

theorem legendreY₂_def (p q r k : ℝ) :
    legendreY₂ p q r k = k ^ (q / p - 1) * (compModulus r q k) ^ (1 - r / p) * KPQRComp p r q k :=
  rfl

private lemma hasDerivAt_hypergeometric_composed {a b c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {g : ℝ → ℝ} {k g' g'' : ℝ} (hg : HasDerivAt g g' k) (hg' : HasDerivAt (deriv g) g'' k)
    (hdiff : ∀ᶠ t in 𝓝 k, DifferentiableAt ℝ g t) (hgk : |g k| < 1)
    (hopen : ∀ᶠ t in 𝓝 k, |g t| < 1) :
    let h := fun t ↦ ordinaryHypergeometric a b c (g t)
    HasDerivAt h (deriv (ordinaryHypergeometric a b c) (g k) * g') k ∧
    HasDerivAt (deriv h) (deriv (deriv (ordinaryHypergeometric a b c)) (g k) * g' ^ 2 +
      deriv (ordinaryHypergeometric a b c) (g k) * g'') k := by
  have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using hc (n + 1)
  have hgk_norm : ‖g k‖ < 1 := by rwa [Real.norm_eq_abs]
  have hd_f := (hasDerivAt_ordinaryHypergeometric a b hc hgk_norm).congr_deriv
    (hasDerivAt_ordinaryHypergeometric a b hc hgk_norm).deriv.symm
  refine ⟨hd_f.comp k hg, ?_⟩
  have hev_deriv : deriv (fun t ↦ ordinaryHypergeometric a b c (g t)) =ᶠ[𝓝 k]
      fun t ↦ (a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) (g t)) * deriv g t := by
    filter_upwards [hopen, hdiff] with t ht hgt
    have htn : ‖g t‖ < 1 := by rwa [Real.norm_eq_abs]
    exact ((hasDerivAt_ordinaryHypergeometric a b hc htn).comp t hgt.hasDerivAt).deriv
  have hev_f : deriv (ordinaryHypergeometric a b c) =ᶠ[𝓝 (g k)]
      fun x ↦ a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) x := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (show g k ∈ Metric.ball (0 : ℝ) 1 by simpa [Metric.mem_ball] using hgk_norm)] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx; exact deriv_ordinaryHypergeometric a b hc hx
  have hd_f' : HasDerivAt (fun x ↦ a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) x)
      (deriv (deriv (ordinaryHypergeometric a b c)) (g k)) (g k) := by
    rw [Filter.EventuallyEq.deriv_eq hev_f]
    have hd2 := (hasDerivAt_ordinaryHypergeometric (a + 1) (b + 1) hc1 hgk_norm).const_mul
      (a * b / c)
    exact hd2.congr_deriv hd2.deriv.symm
  refine (((hd_f'.comp k hg).mul hg').congr_of_eventuallyEq hev_deriv).congr_deriv ?_
  have hf_val : a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) (g k) =
      deriv (ordinaryHypergeometric a b c) (g k) :=
    (hasDerivAt_ordinaryHypergeometric a b hc hgk_norm).deriv.symm
  dsimp only [Function.comp_apply]; rw [hf_val, hg.deriv]; ring

private lemma hasDerivAt_rpow_snd {q k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ t ^ q) (q * k ^ (q - 1)) k ∧
    HasDerivAt (deriv (fun t : ℝ ↦ t ^ q)) (q * (q - 1) * k ^ (q - 2)) k := by
  have hg : HasDerivAt (fun t : ℝ ↦ t ^ q) (q * k ^ (q - 1)) k := by
    simpa using (hasDerivAt_id k).rpow_const (p := q) (Or.inl hk.1.ne')
  have hev : deriv (fun t : ℝ ↦ t ^ q) =ᶠ[𝓝 k] fun t : ℝ ↦ q * t ^ (q - 1) := by
    filter_upwards [Ioo_mem_nhds hk.1 hk.2] with t ht
    simpa using ((hasDerivAt_id t).rpow_const (p := q) (Or.inl ht.1.ne')).deriv
  have hq2 : q - 1 - 1 = q - 2 := by ring
  refine ⟨hg, (((hasDerivAt_id k).rpow_const (p := q - 1) (Or.inl hk.1.ne')).const_mul q
    |>.congr_of_eventuallyEq hev).congr_deriv ?_⟩
  simp only [id_eq, hq2]; ring

/-- Lemma 5.2 (part 1, Eq. `\eqref{eq:y1y2sol}`): $y_1(k) = K_{p,q,r}(k)$ is twice
differentiable on $(0, 1)$ and solves the second-order linear ODE Eq. `(5.5)`. -/
theorem legendreY₁_ode {p q r k : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hk : k ∈ Set.Ioo 0 1) :
    DifferentiableAt ℝ (legendreY₁ p q r) k ∧
    DifferentiableAt ℝ (deriv (legendreY₁ p q r)) k ∧
    k * (compModulus r q k) ^ r * deriv (deriv (legendreY₁ p q r)) k +
      (2 - q / p - (2 + q / conjExp r) * k ^ q) * deriv (legendreY₁ p q r) k -
      (q / conjExp r) * k ^ (q - 1) * legendreY₁ p q r k = 0 := by
  have ⟨hp0, hq0, hr0⟩ : 0 < p ∧ 0 < q ∧ 0 < r := ⟨by linarith, by linarith, by linarith⟩
  set a : ℝ := 1 / q; set b : ℝ := 1 / conjExp r; set c : ℝ := 1 / conjExp p + 1 / q
  have hc := pos_add_nat_ne_zero (add_pos (one_div_pos.mpr (conjExp_pos hp)) (one_div_pos.mpr hq0))
  have hkq_norm : ‖k ^ q‖ < 1 := by rw [Real.norm_eq_abs]; exact rpow_abs_lt_one hq0 hk
  obtain ⟨hg, hg'⟩ := hasDerivAt_rpow_snd (q := q) hk
  have hdiff_g : ∀ᶠ t in 𝓝 k, DifferentiableAt ℝ (fun s : ℝ ↦ s ^ q) t := by
    filter_upwards [Ioo_mem_nhds hk.1 hk.2] with t ht
    exact (hasDerivAt_rpow_snd (q := q) ht).1.differentiableAt
  have hopen : ∀ᶠ t in 𝓝 k, |t ^ q| < 1 := by
    filter_upwards [Ioo_mem_nhds hk.1 hk.2] with t ht; exact rpow_abs_lt_one hq0 ht
  obtain ⟨hd1, hd2⟩ := hasDerivAt_hypergeometric_composed (a := a) (b := b) (c := c)
    hc hg hg' hdiff_g (rpow_abs_lt_one hq0 hk) hopen
  have hev_y1 : legendreY₁ p q r =ᶠ[𝓝 k]
      fun t ↦ (piPQ p q / 2) * ordinaryHypergeometric a b c (t ^ q) := by
    filter_upwards [Ioo_mem_nhds hk.1 hk.2] with t ht
    exact KPQR_eq_hypergeometric hp hq0 hr (Set.Ioo_subset_Ico_self ht)
  have hd1_y1 := (hd1.const_mul (piPQ p q / 2)).congr_of_eventuallyEq hev_y1
  have hev_dy1 : deriv (legendreY₁ p q r) =ᶠ[𝓝 k]
      fun t ↦ (piPQ p q / 2) * deriv (fun s ↦ ordinaryHypergeometric a b c (s ^ q)) t := by
    filter_upwards [hev_y1.eventuallyEq_nhds] with t ht
    rw [Filter.EventuallyEq.deriv_eq ht, deriv_const_mul_field]
  have hd2_y1 := (hd2.const_mul (piPQ p q / 2)).congr_of_eventuallyEq hev_dy1
  refine ⟨hd1_y1.differentiableAt, hd2_y1.differentiableAt, ?_⟩
  rw [hd1_y1.deriv, hd2_y1.deriv, legendreY₁_def,
    KPQR_eq_hypergeometric hp hq0 hr (Set.Ioo_subset_Ico_self hk),
    compModulus_rpow hq0 hr0.ne' (Set.Ioo_subset_Ico_self hk)]
  have hc_lin : (1 - 1 / q) + (2 / q - 1 / p) - (1 - 1 / q + 2 / q + 1 / conjExp r) * k ^ q =
      c - (a + b + 1) * k ^ q := by
    dsimp only [a, b, c]; rw [← one_sub_one_div_eq_one_div_conjExp hp0.ne']; ring
  set F := ordinaryHypergeometric a b c (k ^ q)
  set F' := deriv (ordinaryHypergeometric a b c) (k ^ q)
  set F'' := deriv (deriv (ordinaryHypergeometric a b c)) (k ^ q)
  calc k * (1 - k ^ q) * ((piPQ p q / 2) * (F'' * (q * k ^ (q - 1)) ^ 2 +
        F' * (q * (q - 1) * k ^ (q - 2)))) +
      (2 - q / p - (2 + q / conjExp r) * k ^ q) * ((piPQ p q / 2) * (F' * (q * k ^ (q - 1)))) -
      (q / conjExp r) * k ^ (q - 1) * ((piPQ p q / 2) * F)
      = (piPQ p q / 2) * (q ^ 2 * k ^ (q - 1)) *
          ((k * k ^ (q - 1)) * (1 - k ^ q) * F'' +
            ((1 - k ^ q) * (1 - 1 / q) * (k * k ^ (q - 2)) / k ^ (q - 1) +
              (2 / q - 1 / p - (2 / q + 1 / conjExp r) * k ^ q)) * F' -
            (1 / q) * (1 / conjExp r) * F) := by
        field_simp [hq0.ne', (Real.rpow_pos_of_pos hk.1 (q - 1)).ne']; ring
    _ = (piPQ p q / 2) * (q ^ 2 * k ^ (q - 1)) *
          (k ^ q * (1 - k ^ q) * F'' + (c - (a + b + 1) * k ^ q) * F' - a * b * F) := by
        rw [rpow_mul_sub_one q hk.1.ne', rpow_mul_sub_two q hk.1.ne',
          mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hk.1 (q - 1)).ne', ← hc_lin]
        dsimp only [a, b]; ring
    _ = 0 := by rw [ordinaryHypergeometric_ode a b hc hkq_norm]; ring

private lemma legendreY₂_poly_id {p q r kq F F' F'' : ℝ}
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hr0 : r ≠ 0) :
    let α := q / p - 1; let β := 1 / r - 1 / p
    q ^ 2 * kq ^ 2 * (1 - kq) ^ 2 * F'' +
      (-(q - 1) * (1 - kq) - 2 * (α * (1 - kq) - β * q * kq) -
        (2 - q / p - (2 + q * (1 - 1 / r)) * kq)) * (q * kq * (1 - kq) * F') +
      (α * (α - 1) * (1 - kq) ^ 2 - α * β * q * kq * (1 - kq) -
        β * q * (α + q - 1) * kq * (1 - kq) + β * (β - 1) * q ^ 2 * kq ^ 2 +
        (2 - q / p - (2 + q * (1 - 1 / r)) * kq) * (α * (1 - kq) - β * q * kq) -
        q * (1 - 1 / r) * kq * (1 - kq)) * F =
    q ^ 2 * kq * (1 - kq) * ((1 - kq) * (1 - (1 - kq)) * F'' +
      ((1 - 1 / p + 1 / r) - (1 / r + (1 - 1 / q) + 1) * (1 - kq)) * F' -
      (1 / r) * (1 - 1 / q) * F) := by
  dsimp only; field_simp [hp0, hq0, hr0]; ring

private lemma legendreY₂_alg_id {k kq1 kq2 q p icr α β psi c F F' F'' : ℝ}
    (hk0 : k ≠ 0) (hY0 : 1 - k * kq1 ≠ 0) (hk2 : k * kq2 = kq1) :
    k * (1 - k * kq1) * ((psi * ((α / k - β * q * kq1 / (1 - k * kq1)) ^ 2 +
        (-(α / k ^ 2) - β * q * ((q - 1) * kq2 * (1 - k * kq1) +
          q * kq1 * kq1) / (1 - k * kq1) ^ 2))) * (c * F) +
      (psi * (α / k - β * q * kq1 / (1 - k * kq1))) * (c * (F' * -(q * kq1))) +
      ((psi * (α / k - β * q * kq1 / (1 - k * kq1))) * (c * (F' * -(q * kq1))) +
        psi * (c * (F'' * (-(q * kq1)) ^ 2 + F' * -(q * (q - 1) * kq2))))) +
    (2 - q / p - (2 + q * icr) * (k * kq1)) *
      ((psi * (α / k - β * q * kq1 / (1 - k * kq1))) * (c * F) +
        psi * (c * (F' * -(q * kq1)))) -
    q * icr * kq1 * (psi * (c * F)) =
    psi * c / (k * (1 - k * kq1)) *
      (q ^ 2 * (k * kq1) ^ 2 * (1 - k * kq1) ^ 2 * F'' +
        (-(q - 1) * (1 - k * kq1) - 2 * (α * (1 - k * kq1) - β * q * (k * kq1)) -
          (2 - q / p - (2 + q * icr) * (k * kq1))) * (q * (k * kq1) * (1 - k * kq1) * F') +
        (α * (α - 1) * (1 - k * kq1) ^ 2 - α * β * q * (k * kq1) * (1 - k * kq1) -
          β * q * (α + q - 1) * (k * kq1) * (1 - k * kq1) + β * (β - 1) * q ^ 2 * (k * kq1) ^ 2 +
          (2 - q / p - (2 + q * icr) * (k * kq1)) * (α * (1 - k * kq1) - β * q * (k * kq1)) -
          q * icr * (k * kq1) * (1 - k * kq1)) * F) := by
  have h2 : k ^ 2 * kq2 = k * kq1 := by linear_combination k * hk2
  field_simp [hk0, hY0]
  linear_combination -psi * c * q * (q - 1) * (1 - k * kq1) * ((1 - k * kq1) * F' + β * F) * h2

/-- Lemma 5.2 (part 2, Eq. `\eqref{eq:y1y2sol}`): $y_2(k)$ is twice differentiable on $(0, 1)$
and solves the second-order linear ODE Eq. `(5.5)`. -/
theorem legendreY₂_ode {p q r k : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hk : k ∈ Set.Ioo 0 1) :
    DifferentiableAt ℝ (legendreY₂ p q r) k ∧
    DifferentiableAt ℝ (deriv (legendreY₂ p q r)) k ∧
    k * (compModulus r q k) ^ r * deriv (deriv (legendreY₂ p q r)) k +
      (2 - q / p - (2 + q / conjExp r) * k ^ q) * deriv (legendreY₂ p q r) k -
      (q / conjExp r) * k ^ (q - 1) * legendreY₂ p q r k = 0 := by
  have ⟨hp0, hq0, hr0⟩ : 0 < p ∧ 0 < q ∧ 0 < r := ⟨by linarith, by linarith, by linarith⟩
  set a : ℝ := 1 / r; set b : ℝ := 1 / conjExp q; set c : ℝ := 1 / conjExp p + 1 / r
  have hc := pos_add_nat_ne_zero (add_pos (one_div_pos.mpr (conjExp_pos hp)) (one_div_pos.mpr hr0))
  have hsub_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < 1 - t ^ q := fun _ ht ↦
    sub_pos.mpr (rpow_lt_one_Ioo hq0 ht)
  have hw_abs : |1 - k ^ q| < 1 := by
    rw [abs_of_pos (hsub_pos k hk)]; linarith [rpow_pos_Ioo (q := q) hk]
  have hw_norm : ‖1 - k ^ q‖ < 1 := by rwa [Real.norm_eq_abs]
  obtain ⟨hg0, _⟩ := hasDerivAt_rpow_snd (q := q) hk
  have hg : HasDerivAt (fun t : ℝ ↦ 1 - t ^ q) (-(q * k ^ (q - 1))) k := by
    simpa using hg0.const_sub 1
  have hdiff_g : ∀ᶠ t in 𝓝 k, DifferentiableAt ℝ (fun s : ℝ ↦ 1 - s ^ q) t := by
    filter_upwards [Ioo_mem_nhds hk.1 hk.2] with t ht
    exact ((hasDerivAt_rpow_snd (q := q) ht).1.const_sub 1).differentiableAt
  have hev_g' : deriv (fun t : ℝ ↦ 1 - t ^ q) =ᶠ[𝓝 k] fun t : ℝ ↦ -(q * t ^ (q - 1)) := by
    filter_upwards [Ioo_mem_nhds hk.1 hk.2] with t ht
    simpa using ((hasDerivAt_rpow_snd (q := q) ht).1.const_sub 1).deriv
  have hg' : HasDerivAt (deriv (fun t : ℝ ↦ 1 - t ^ q)) (-(q * (q - 1) * k ^ (q - 2))) k := by
    have hq2 : q - 1 - 1 = q - 2 := by ring
    refine (((((hasDerivAt_id k).rpow_const (p := q - 1)
      (Or.inl hk.1.ne')).const_mul q).neg).congr_of_eventuallyEq hev_g').congr_deriv ?_
    simp only [id_eq, hq2]; ring
  have hopen : ∀ᶠ t in 𝓝 k, |1 - t ^ q| < 1 := by
    filter_upwards [Ioo_mem_nhds hk.1 hk.2] with t ht
    rw [abs_of_pos (hsub_pos t ht)]; linarith [rpow_pos_Ioo (q := q) ht]
  obtain ⟨hdz1, hdz2⟩ := hasDerivAt_hypergeometric_composed (a := a) (b := b) (c := c)
    hc hg hg' hdiff_g hw_abs hopen
  let z : ℝ → ℝ := fun t ↦ (piPQ p r / 2) * ordinaryHypergeometric a b c (1 - t ^ q)
  have hev_z : KPQRComp p r q =ᶠ[𝓝 k] z := by
    filter_upwards [Ioo_mem_nhds hk.1 hk.2] with t ht
    rw [KPQRComp_def, KPQR_eq_hypergeometric hp hr0 hq
      (Set.Ioo_subset_Ico_self (compModulus_mem_Ioo hq0 hr0 ht)),
      compModulus_rpow hq0 hr0.ne' (Set.Ioo_subset_Ico_self ht)]
  have hdz_k := hdz1.const_mul (piPQ p r / 2)
  have hev_dz : deriv z =ᶠ[𝓝 k]
      fun t ↦ (piPQ p r / 2) * deriv (fun s ↦ ordinaryHypergeometric a b c (1 - s ^ q)) t := by
    filter_upwards [Ioo_mem_nhds hk.1 hk.2] with t _; dsimp only [z]; rw [deriv_const_mul_field]
  have hdz2_k := (hdz2.const_mul (piPQ p r / 2)).congr_of_eventuallyEq hev_dz
  set α : ℝ := q / p - 1; set β : ℝ := 1 / r - 1 / p
  let ψ : ℝ → ℝ := fun t ↦ t ^ α * (1 - t ^ q) ^ β
  let R : ℝ → ℝ := fun t ↦ α / t - β * q * t ^ (q - 1) / (1 - t ^ q)
  have hψ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ (ψ t * R t) t := fun t ht ↦ by
    refine (((hasDerivAt_id t).rpow_const (p := α) (Or.inl ht.1.ne')).mul
      ((((hasDerivAt_id t).rpow_const (p := q) (Or.inl ht.1.ne')).const_sub 1).rpow_const
        (p := β) (Or.inl (hsub_pos t ht).ne'))).congr_deriv ?_
    simp only [ψ, R, id_eq]; field_simp [ht.1.ne', (hsub_pos t ht).ne']
    linear_combination α * (1 - t ^ q) ^ β * (1 - t ^ q) * rpow_mul_sub_one α ht.1.ne' -
      β * q * t ^ α * t ^ (q - 1) * t * rpow_mul_sub_one β (hsub_pos t ht).ne'
  have hR_deriv : HasDerivAt R
      (-(α / k ^ 2) - β * q * ((q - 1) * k ^ (q - 2) * (1 - k ^ q) +
        q * k ^ (q - 1) * k ^ (q - 1)) / (1 - k ^ q) ^ 2) k := by
    have hq2 : q - 1 - 1 = q - 2 := by ring
    refine (((hasDerivAt_id k).inv hk.1.ne' |>.const_mul α).sub
      ((((hasDerivAt_id k).rpow_const (p := q - 1) (Or.inl hk.1.ne')).const_mul (β * q)).div
        (((hasDerivAt_id k).rpow_const (p := q) (Or.inl hk.1.ne')).const_sub 1)
        (hsub_pos k hk).ne')).congr_deriv ?_
    simp only [id_eq, hq2]; field_simp [hk.1.ne', (hsub_pos k hk).ne']; ring
  have hψ''_deriv : HasDerivAt (fun t ↦ ψ t * R t)
      (ψ k * (R k ^ 2 + (-(α / k ^ 2) - β * q * ((q - 1) * k ^ (q - 2) * (1 - k ^ q) +
        q * k ^ (q - 1) * k ^ (q - 1)) / (1 - k ^ q) ^ 2))) k := by
    refine ((hψ_deriv k hk).mul hR_deriv).congr_deriv ?_; ring
  have hev_y2 : legendreY₂ p q r =ᶠ[𝓝 k] fun t ↦ ψ t * z t := by
    filter_upwards [Ioo_mem_nhds hk.1 hk.2, hev_z] with t ht hzt
    rw [legendreY₂_def, hzt]; simp only [ψ, compModulus_def, ← Real.rpow_mul (hsub_pos t ht).le]
    congr 2; dsimp only [β]; field_simp [hp0.ne', hr0.ne']
  have hdy2_1 := ((hψ_deriv k hk).mul hdz_k).congr_of_eventuallyEq hev_y2
  have hev_dy2 : deriv (legendreY₂ p q r) =ᶠ[𝓝 k] fun t ↦ (ψ t * R t) * z t + ψ t * deriv z t := by
    filter_upwards [Ioo_mem_nhds hk.1 hk.2, hev_y2.eventuallyEq_nhds] with t ht hyt
    rw [Filter.EventuallyEq.deriv_eq hyt]
    have htn : ‖1 - t ^ q‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (hsub_pos t ht)]; linarith [rpow_pos_Ioo (q := q) ht]
    have hzt_diff : DifferentiableAt ℝ z t :=
      (((hasDerivAt_ordinaryHypergeometric a b hc htn).comp t
        (((hasDerivAt_id t).rpow_const (p := q) (Or.inl ht.1.ne')).const_sub 1)).const_mul
        (piPQ p r / 2)).differentiableAt
    exact ((hψ_deriv t ht).mul hzt_diff.hasDerivAt).deriv
  have hdy2_2 := ((hψ''_deriv.mul hdz_k.differentiableAt.hasDerivAt).add
    ((hψ_deriv k hk).mul hdz2_k)).congr_of_eventuallyEq hev_dy2
  refine ⟨hdy2_1.differentiableAt, hdy2_2.differentiableAt, ?_⟩
  rw [hdy2_1.deriv, hdy2_2.deriv, hev_y2.self_of_nhds,
    compModulus_rpow hq0 hr0.ne' (Set.Ioo_subset_Ico_self hk), hdz_k.deriv]
  have hode := ordinaryHypergeometric_ode a b hc hw_norm
  have halg := legendreY₂_alg_id (k := k) (kq1 := k ^ (q - 1)) (kq2 := k ^ (q - 2)) (q := q)
    (p := p) (icr := 1 / conjExp r) (α := α) (β := β) (psi := ψ k) (c := piPQ p r / 2)
    (F := ordinaryHypergeometric a b c (1 - k ^ q))
    (F' := deriv (ordinaryHypergeometric a b c) (1 - k ^ q))
    (F'' := deriv (deriv (ordinaryHypergeometric a b c)) (1 - k ^ q))
    hk.1.ne' (by rw [rpow_mul_sub_one q hk.1.ne']; exact (hsub_pos k hk).ne')
    (rpow_mul_sub_two q hk.1.ne')
  rw [rpow_mul_sub_one q hk.1.ne'] at halg
  have hpoly := legendreY₂_poly_id (kq := k ^ q) (F := ordinaryHypergeometric a b c (1 - k ^ q))
    (F' := deriv (ordinaryHypergeometric a b c) (1 - k ^ q))
    (F'' := deriv (deriv (ordinaryHypergeometric a b c)) (1 - k ^ q)) hp0.ne' hq0.ne' hr0.ne'
  have hq_c : 1 / conjExp q = 1 - 1 / q := (one_sub_one_div_eq_one_div_conjExp hq0.ne').symm
  have hr_c : 1 / conjExp r = 1 - 1 / r := (one_sub_one_div_eq_one_div_conjExp hr0.ne').symm
  have hode' : (1 - k ^ q) * (1 - (1 - k ^ q)) *
      deriv (deriv (ordinaryHypergeometric a b c)) (1 - k ^ q) +
      ((1 - 1 / p + 1 / r) - (1 / r + (1 - 1 / q) + 1) * (1 - k ^ q)) *
      deriv (ordinaryHypergeometric a b c) (1 - k ^ q) -
      (1 / r) * (1 - 1 / q) * ordinaryHypergeometric a b c (1 - k ^ q) = 0 := by
    rwa [show (1 - 1 / p + 1 / r) - (1 / r + (1 - 1 / q) + 1) * (1 - k ^ q) =
        c - (a + b + 1) * (1 - k ^ q) by
        dsimp only [a, b, c]; rw [← one_sub_one_div_eq_one_div_conjExp hp0.ne', hq_c],
      show (1 / r) * (1 - 1 / q) = a * b by dsimp only [a, b]; rw [hq_c]]
  dsimp only [z, R] at halg ⊢; rw [show q / conjExp r = q * (1 / conjExp r) by ring]
  rw [hr_c] at halg ⊢; rw [halg, hpoly, hode']; ring

private lemma wronskian_legendreY₁_legendreY₂_alg {k kq psi kr1 K E K' E' alpha L p q r : ℝ}
    (hk0 : k ≠ 0) (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hr0 : r ≠ 0) (hkr1 : kr1 ≠ 0)
    (halpha_def : alpha = 1 / q + 1 / r - 1 / p)
    (halpha : (q / p - 1) * (1 - kq) - (1 - r / p) * (q / r) * kq +
      (q / r) * (alpha * r - (1 - kq)) = kq)
    (hL : L = E * K' + K * E' - K * K') :
    K * ((psi * (1 - kq) * (q / p - 1) -
        kq * psi * kr1 * ((1 - r / p) * (q / (r * kr1)))) / k * K' +
      psi * (q * ((alpha * r - (1 - kq)) * K' - alpha * r * E') / (r * k))) -
      (-(alpha * q - kq) * K + alpha * q * E) / k * (psi * K') =
      -(alpha * q * L) * (psi / k) := by
  rw [hL]; field_simp [hk0, hp0, hq0, hr0, hkr1] at halpha_def halpha ⊢
  linear_combination r * kr1 * psi * K' * halpha + psi * K' * (K - r * kr1) * halpha_def

/-- Lemma 5.4 (`\label{lem:WisL}`, Eq. `\eqref{eq:WisL}`): Wronskian of $y_1$ and $y_2$ in
terms of $L(k)$ on $(0, 1)$. -/
theorem wronskian_legendreY₁_legendreY₂_eq_legendreExpr {p q r k : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (hk : k ∈ Set.Ioo 0 1) :
    wronskian (legendreY₁ p q r) (legendreY₂ p q r) k =
      -(legendreAlpha p q r * q * legendreExpr p q r k) /
        (k ^ (2 - q / p) * (compModulus r q k) ^ (r / p + r - 1)) := by
  have ⟨hp0, hq0, hr0⟩ : 0 < p ∧ 0 < q ∧ 0 < r := ⟨by linarith, by linarith, by linarith⟩
  have hk'0 := compModulus_pos (r := r) hq0 (Set.Ioo_subset_Ico_self hk)
  have hkr := compModulus_rpow hq0 hr0.ne' (Set.Ioo_subset_Ico_self hk)
  let ψ : ℝ → ℝ := fun t ↦ t ^ (q / p - 1) * (compModulus r q t) ^ (1 - r / p)
  have hd_ψ : HasDerivAt ψ
      ((q / p - 1) * k ^ (q / p - 2) * (compModulus r q k) ^ (1 - r / p) +
        k ^ (q / p - 1) * ((1 - r / p) * (compModulus r q k) ^ (-(r / p)) *
          (-(q * k ^ (q - 1) / (r * (compModulus r q k) ^ (r - 1)))))) k := by
    simpa only [show q / p - 1 - 1 = q / p - 2 by ring, show 1 - r / p - 1 = -(r / p) by ring]
      using hasDerivAt_rpow_mul_compModulus (α := q / p - 1) (β := 1 - r / p) hq0 hr0 hk
  have hdenom : k ^ (q / p - 1) * (compModulus r q k) ^ (1 - r / p) /
      (k * (compModulus r q k) ^ r) =
      1 / (k ^ (2 - q / p) * (compModulus r q k) ^ (r / p + r - 1)) := by
    rw [div_eq_div_iff (mul_ne_zero hk.1.ne' (Real.rpow_pos_of_pos hk'0 _).ne')
      (mul_ne_zero (Real.rpow_pos_of_pos hk.1 _).ne' (Real.rpow_pos_of_pos hk'0 _).ne'), one_mul,
      mul_mul_mul_comm, ← Real.rpow_add hk.1, show q / p - 1 + (2 - q / p) = 1 by ring,
      Real.rpow_one, ← Real.rpow_add hk'0, show 1 - r / p + (r / p + r - 1) = r by ring]
  have hy1_eq : legendreY₁ p q r = KPQR p q r := rfl
  have hy2_eq : legendreY₂ p q r = ψ * KPQRComp p r q := rfl
  simp only [wronskian_def, hy1_eq, hy2_eq, (hasDerivAt_KPQR hp hq hr hk).deriv,
    (hd_ψ.mul (hasDerivAt_KPQRComp hp hq hr hk)).deriv]
  dsimp only [Pi.mul_apply]
  rw [div_eq_mul_inv (-(legendreAlpha p q r * q * legendreExpr p q r k)), ← one_div, ← hdenom]
  have hk'_r_ne : (compModulus r q k) ^ r ≠ 0 := (Real.rpow_pos_of_pos hk'0 _).ne'
  have hk'_r1_ne : (compModulus r q k) ^ (r - 1) ≠ 0 := (Real.rpow_pos_of_pos hk'0 _).ne'
  have halpha_eq : (q / p - 1) * (1 - k ^ q) - (1 - r / p) * (q / r) * k ^ q +
      (q / r) * (legendreAlpha p q r * r - (1 - k ^ q)) = k ^ q := by
    rw [legendreAlpha_def]; field_simp [hp0.ne', hq0.ne', hr0.ne']; ring
  have hk'_neg : (compModulus r q k) ^ (-(r / p)) * (compModulus r q k) ^ r =
      (compModulus r q k) ^ (1 - r / p) * (compModulus r q k) ^ (r - 1) := by
    rw [← Real.rpow_add hk'0, ← Real.rpow_add hk'0]; congr 1; ring
  have hterm1 : ((q / p - 1) * k ^ (q / p - 2) * (compModulus r q k) ^ (1 - r / p) +
      k ^ (q / p - 1) * ((1 - r / p) * (compModulus r q k) ^ (-(r / p)) *
        (-(q * k ^ (q - 1) / (r * (compModulus r q k) ^ (r - 1)))))) * KPQRComp p r q k =
      ((ψ k * (1 - k ^ q) * (q / p - 1) -
        k ^ q * ψ k * (compModulus r q k) ^ (r - 1) *
          ((1 - r / p) * (q / (r * (compModulus r q k) ^ (r - 1))))) /
        (k * (compModulus r q k) ^ r)) * KPQRComp p r q k := by
    congr 1; rw [eq_div_iff (mul_ne_zero hk.1.ne' hk'_r_ne)]; dsimp only [ψ]
    have h1 : k * (k ^ (q / p - 2) * (compModulus r q k) ^ (1 - r / p)) =
        k ^ (q / p - 1) * (compModulus r q k) ^ (1 - r / p) := by
      rw [← mul_assoc, rpow_mul_sub_two (q / p) hk.1.ne']
    have h2 : k * (k ^ (q / p - 1) * ((compModulus r q k) ^ (-(r / p)) *
        (k ^ (q - 1) * (compModulus r q k) ^ r))) =
        k ^ q * (k ^ (q / p - 1) * (compModulus r q k) ^ (1 - r / p)) *
          (compModulus r q k) ^ (r - 1) := by
      calc _ = (k * k ^ (q - 1)) * k ^ (q / p - 1) *
              ((compModulus r q k) ^ (-(r / p)) * (compModulus r q k) ^ r) := by ring
        _ = _ := by rw [rpow_mul_sub_one q hk.1.ne', hk'_neg]; ring
    linear_combination (compModulus r q k) ^ r * (q / p - 1) * h1 -
      ((1 - r / p) * (q / (r * (compModulus r q k) ^ (r - 1)))) * h2 +
      (k ^ (q / p - 1) * (compModulus r q k) ^ (1 - r / p)) * (q / p - 1) * hkr
  rw [hterm1, show ∀ A : ℝ, A / (r * k * (compModulus r q k) ^ r) =
    (A / (r * k)) / (compModulus r q k) ^ r from fun A ↦ by rw [div_div, mul_assoc]]
  have halg' := congrArg (· * (k * r)) (wronskian_legendreY₁_legendreY₂_alg (p := p) (q := q)
    (r := r) (kq := k ^ q) (psi := ψ k) (kr1 := (compModulus r q k) ^ (r - 1))
    (K := KPQR p q r k) (E := EPQR p q r k) (K' := KPQRComp p r q k) (E' := EPQRComp p r q k)
    (alpha := legendreAlpha p q r) (L := legendreExpr p q r k)
    hk.1.ne' hp0.ne' hq0.ne' hr0.ne' hk'_r1_ne (legendreAlpha_def p q r)
    halpha_eq (legendreExpr_def p q r k))
  have h1kq_ne : 1 - k ^ q ≠ 0 := by rwa [← hkr]
  simp only [hkr]; dsimp only [ψ] at halg' ⊢
  field_simp [hk.1.ne', hr0.ne', h1kq_ne] at halg' ⊢; exact halg'

/-! ### 4. Three-Parameter Legendre-Type Relation and Specializations (Theorem 5.5) -/

/-- Direct derivative identity $L'(k) = 0$ on $(0, 1)$ (Remark 5.6). -/
theorem hasDerivAt_legendreExpr {p q r k : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hk : k ∈ Set.Ioo 0 1) :
    HasDerivAt (legendreExpr p q r) 0 k := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hk'0 := compModulus_pos (r := r) (zero_lt_one.trans hq) (Set.Ioo_subset_Ico_self hk)
  refine ((((hasDerivAt_EPQR hp hq hr hk).mul (hasDerivAt_KPQRComp hp hq hr hk)).add
    ((hasDerivAt_KPQR hp hq hr hk).mul (hasDerivAt_EPQRComp hp hq hr hk))).sub
    ((hasDerivAt_KPQR hp hq hr hk).mul (hasDerivAt_KPQRComp hp hq hr hk))).congr_deriv ?_
  field_simp [hk.1.ne', hr0.ne', (Real.rpow_pos_of_pos hk'0 r).ne']
  linear_combination r * (KPQR p q r k * (KPQRComp p r q k - EPQRComp p r q k)) *
    rpow_mul_sub_one q hk.1.ne'

private lemma legendreExpr_const {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    {x k : ℝ} (hx : x ∈ Set.Ioo 0 1) (hk : k ∈ Set.Ioo 0 1) :
    legendreExpr p q r x = legendreExpr p q r k :=
  isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (0 : ℝ) 1).isPreconnected
    (fun _ ht ↦ (hasDerivAt_legendreExpr hp hq hr ht).differentiableAt.differentiableWithinAt)
    (fun _ ht ↦ (hasDerivAt_legendreExpr hp hq hr ht).deriv) hx hk

/-- Lemma 5.3 (`\label{lem:WisC}`, Eq. `\eqref{eq:WisC}`): there is a constant $C \in \mathbb{R}$
with $W(y_1, y_2; k) = C / (k^{2 - q/p} (k')^{r/p + r - 1})$ for all $k \in (0, 1)$. -/
theorem wronskian_legendreY₁_legendreY₂_eq_const_div {p q r : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) :
    ∃ C : ℝ, ∀ k ∈ Set.Ioo (0 : ℝ) 1,
      wronskian (legendreY₁ p q r) (legendreY₂ p q r) k =
        C / (k ^ (2 - q / p) * (compModulus r q k) ^ (r / p + r - 1)) := by
  refine ⟨-(legendreAlpha p q r * q * legendreExpr p q r (1 / 2)), fun k hk ↦ ?_⟩
  rw [wronskian_legendreY₁_legendreY₂_eq_legendreExpr hp hq hr hk,
    legendreExpr_const hp hq hr (x := 1 / 2) ⟨by norm_num, by norm_num⟩ hk]

private lemma tendsto_of_const_on_Ioo {f : ℝ → ℝ} {c : ℝ}
    (h : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f x = c) : Tendsto f (𝓝[>] 0) (𝓝 c) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx; exact (h x hx).symm

private lemma tendsto_KPQR_nhdsGT_zero {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) :
    Tendsto (KPQR p q r) (𝓝[>] 0) (𝓝 (piPQ p q / 2)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  set a : ℝ := 1 / q; set b : ℝ := 1 / conjExp r; set c : ℝ := 1 / conjExp p + 1 / q
  have hc := pos_add_nat_ne_zero (add_pos (one_div_pos.mpr (conjExp_pos hp)) (one_div_pos.mpr hq0))
  have hcont_f : ContinuousAt (ordinaryHypergeometric a b c) ((0 : ℝ) ^ q) := by
    rw [Real.zero_rpow hq0.ne']
    exact (hasDerivAt_ordinaryHypergeometric a b hc (by norm_num : ‖(0 : ℝ)‖ < 1)).continuousAt
  have h0 : (piPQ p q / 2) * ordinaryHypergeometric a b c ((0 : ℝ) ^ q) = piPQ p q / 2 := by
    simp [Real.zero_rpow hq0.ne']
  have htend : Tendsto (fun k : ℝ ↦ (piPQ p q / 2) * ordinaryHypergeometric a b c (k ^ q))
      (𝓝[>] 0) (𝓝 (piPQ p q / 2)) := by
    conv_rhs => rw [← h0]
    exact ((ContinuousAt.comp (g := ordinaryHypergeometric a b c) (f := fun k : ℝ ↦ k ^ q)
      hcont_f (continuousAt_id.rpow_const (Or.inr hq0.le))).const_mul
      (piPQ p q / 2)).tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with k hk
  exact (KPQR_eq_hypergeometric hp hq0 hr (Set.Ioo_subset_Ico_self hk)).symm

private lemma intervalIntegrable_one_sub_rpow_neg_div {p q : ℝ} (hp : 1 < p) (hq : 0 < q) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ q) ^ (-(1 / p))) volume 0 1 := by
  convert TauCeti.intervalIntegrable_one_sub_rpow_rpow hq
    (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp)) using 1; ext t; ring_nf

private lemma tendsto_EPQRComp_nhdsGT_zero {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) :
    Tendsto (EPQRComp p r q) (𝓝[>] 0)
      (𝓝 ((1 / r) * ProbabilityTheory.beta (1 / conjExp p + 1 / q) (1 / r))) := by
  have ⟨hq0, hr0⟩ : 0 < q ∧ 0 < r := ⟨by linarith, by linarith⟩
  rw [← EPQR_one_modulus hp hr0 hq]
  let F : ℝ → ℝ → ℝ := fun k t ↦ (1 - (1 - k ^ q) * t ^ r) ^ (1 / q) * (1 - t ^ r) ^ (-(1 / p))
  let bound : ℝ → ℝ := fun t ↦ (1 - t ^ r) ^ (-(1 / p))
  have hbound_int : IntegrableOn bound (Set.Ioo 0 1) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegrable_one_sub_rpow_neg_div hp hr0
  have hmeas : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F k) (volume.restrict (Set.Ioo 0 1)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with k _
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine ((continuousOn_const.sub (continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr0.le))).rpow_const
      fun _ _ ↦ Or.inr (one_div_nonneg.mpr hq0.le)).mul
      ((continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hr0.le)).rpow_const
        fun t ht ↦ Or.inl (sub_pos.mpr (rpow_lt_one_Ioo hr0 ht)).ne')
  have hae_bound : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 1)), ‖F k t‖ ≤ bound t := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with k hk
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
    have htr0 : 0 ≤ t ^ r := Real.rpow_nonneg ht.1.le r
    have htr1 : t ^ r < 1 := rpow_lt_one_Ioo hr0 ht
    have hkq0 : 0 < k ^ q := rpow_pos_Ioo hk
    have hkq1 : k ^ q < 1 := rpow_lt_one_Ioo hq0 hk
    have hbase0 : 0 ≤ 1 - (1 - k ^ q) * t ^ r := by nlinarith
    have hbase1 : 1 - (1 - k ^ q) * t ^ r ≤ 1 := by nlinarith
    have hfac1 : (1 - (1 - k ^ q) * t ^ r) ^ (1 / q) ≤ 1 := by
      simpa using Real.rpow_le_rpow hbase0 hbase1 (one_div_nonneg.mpr hq0.le)
    have hfac2 : 0 ≤ (1 - t ^ r) ^ (-(1 / p)) := Real.rpow_nonneg (sub_pos.mpr htr1).le _
    dsimp only [F, bound]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hbase0 _) hfac2)]
    exact mul_le_of_le_one_left hfac2 hfac1
  have hae_lim : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 1)),
      Tendsto (fun k ↦ F k t) (𝓝[>] 0)
        (𝓝 ((1 - 1 ^ r * t ^ r) ^ (1 / q) * (1 - t ^ r) ^ (-(1 / p)))) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t _ ↦ ?_
    have h0 : 1 - (1 - (0 : ℝ) ^ q) * t ^ r = 1 - 1 ^ r * t ^ r := by simp [Real.zero_rpow hq0.ne']
    have hk_tend : Tendsto (fun k : ℝ ↦ 1 - (1 - k ^ q) * t ^ r) (𝓝[>] 0)
        (𝓝 (1 - 1 ^ r * t ^ r)) := by
      rw [← h0]
      exact ((continuousAt_const.sub ((continuousAt_const.sub
        (continuousAt_id.rpow_const (Or.inr hq0.le))).mul continuousAt_const)).tendsto).mono_left
        nhdsWithin_le_nhds
    exact (hk_tend.rpow_const (Or.inr (one_div_nonneg.mpr hq0.le))).mul tendsto_const_nhds
  rw [EPQR_def, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine (tendsto_integral_filter_of_dominated_convergence bound
    hmeas hae_bound hbound_int hae_lim).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with k hk
  rw [EPQRComp_def, EPQR_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, compModulus_rpow hq0 hr0.ne' (Set.Ioo_subset_Ico_self hk)]

private lemma intervalIntegrable_one_sub_mul_rpow {p q c e : ℝ} (hp : 1 < p) (hq : 0 < q)
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ q) ^ (-(1 / p)) * (1 - c * t ^ q) ^ e) volume 0 1 := by
  refine (intervalIntegrable_one_sub_rpow_neg_div hp hq).mul_continuousOn ?_
  rw [Set.uIcc_of_le zero_le_one]
  exact (continuousOn_const.sub (continuousOn_const.mul
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq.le))).rpow_const fun t ht ↦ Or.inl (sub_pos.mpr
      (by dsimp only [Pi.mul_apply, id_eq]
          have : t ^ q ≤ 1 := by simpa using Real.rpow_le_rpow ht.1 ht.2 hq.le
          nlinarith)).ne'

private lemma abs_EPQR_sub_KPQR_le {p q r k : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hk : k ∈ Set.Ioo 0 1) :
    |EPQR p q r k - KPQR p q r k| ≤ k ^ q * KPQR p q r k := by
  have ⟨hp0, hq0, hr0⟩ : 0 < p ∧ 0 < q ∧ 0 < r := ⟨by linarith, by linarith, by linarith⟩
  have hint1 := intervalIntegrable_one_sub_mul_rpow hp hq0
    (Real.rpow_nonneg hk.1.le q) (rpow_lt_one_Ioo hq0 hk) (e := -(1 - 1 / r))
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ (1 - k ^ q * t ^ q) ^ (1 / r) * (1 - t ^ q) ^ (-(1 / p))) volume 0 1 :=
    (intervalIntegrable_one_sub_mul_rpow hp hq0
      (Real.rpow_nonneg hk.1.le q) (rpow_lt_one_Ioo hq0 hk) (e := 1 / r)).congr fun _ _ ↦
      mul_comm _ _
  have hdiff : KPQR p q r k - EPQR p q r k =
      ∫ t in (0 : ℝ)..1,
        ((1 - t ^ q) ^ (-(1 / p)) * (1 - k ^ q * t ^ q) ^ (-(1 - 1 / r))) * (k ^ q * t ^ q) := by
    rw [KPQR_def, EPQR_def, ← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [Real.zero_rpow hq0.ne']
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simp only [Real.one_rpow, mul_one, sub_self,
          Real.zero_rpow (neg_ne_zero.mpr (one_div_ne_zero hp0.ne'))]; ring
      · have hu : 0 < 1 - k ^ q * t ^ q := sub_pos.mpr (by
          nlinarith [rpow_pos_Ioo (q := q) hk, rpow_pos_Ioo (q := q) ⟨ht0, ht1⟩,
            rpow_lt_one_Ioo hq0 hk, rpow_lt_one_Ioo hq0 ⟨ht0, ht1⟩])
        have hpow : (1 - k ^ q * t ^ q) ^ (-(1 - 1 / r)) * (1 - k ^ q * t ^ q) =
            (1 - k ^ q * t ^ q) ^ (1 / r) := by rw [← Real.rpow_add_one hu.ne']; congr 1; ring
        linear_combination (1 - t ^ q) ^ (-(1 / p)) * hpow
  have hnonneg : 0 ≤ KPQR p q r k - EPQR p q r k := by
    rw [hdiff]; refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by simpa using ht
    have htq : t ^ q ≤ 1 := by simpa using Real.rpow_le_rpow ht'.1 ht'.2 hq0.le
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [ht'.2]) _)
      (Real.rpow_nonneg (by nlinarith [Real.rpow_nonneg hk.1.le q, rpow_lt_one_Ioo hq0 hk]) _))
      (mul_nonneg (Real.rpow_nonneg hk.1.le q) (Real.rpow_nonneg ht'.1 q))
  rw [abs_sub_comm, abs_of_nonneg hnonneg, hdiff, KPQR_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    (hint1.mul_continuousOn (continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq0.le)))
    (hint1.const_mul _) fun t ht ↦ ?_
  have htq : t ^ q ≤ 1 := by simpa using Real.rpow_le_rpow ht.1 ht.2 hq0.le
  have hbase : 0 ≤ (1 - t ^ q) ^ (-(1 / p)) * (1 - k ^ q * t ^ q) ^ (-(1 - 1 / r)) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (by nlinarith [Real.rpow_nonneg hk.1.le q, rpow_lt_one_Ioo hq0 hk]) _)
  calc ((1 - t ^ q) ^ (-(1 / p)) * (1 - k ^ q * t ^ q) ^ (-(1 - 1 / r))) * (k ^ q * t ^ q)
      ≤ ((1 - t ^ q) ^ (-(1 / p)) * (1 - k ^ q * t ^ q) ^ (-(1 - 1 / r))) * k ^ q :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.rpow_nonneg hk.1.le q) htq) hbase
    _ = k ^ q * ((1 - t ^ q) ^ (-(1 / p)) * (1 - k ^ q * t ^ q) ^ (-(1 - 1 / r))) := by ring

private lemma rpow_mul_KPQRComp_le {p q r k : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hk : k ∈ Set.Ioo 0 1) :
    k ^ (q - 1) * KPQRComp p r q k ≤ piPQ p r / 2 := by
  have ⟨hq0, hr0⟩ : 0 < q ∧ 0 < r := ⟨by linarith, by linarith⟩
  have hk'_mem := compModulus_mem_Ioo hq0 hr0 hk
  have hpi_half : piPQ p r / 2 = ∫ t in (0 : ℝ)..1, (1 - t ^ r) ^ (-(1 / p)) := by
    rw [piPQ_def, arcsinPQ_eq_integral_of_nonneg zero_le_one]; ring
  rw [KPQRComp_def, KPQR_def, ← intervalIntegral.integral_const_mul, hpi_half]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((intervalIntegrable_one_sub_mul_rpow hp hr0 (Real.rpow_nonneg hk'_mem.1.le r)
      (rpow_lt_one_Ioo hr0 hk'_mem) (e := -(1 - 1 / q))).const_mul _)
    (intervalIntegrable_one_sub_rpow_neg_div hp hr0) fun t ht ↦ ?_
  have htr : t ^ r ≤ 1 := by simpa using Real.rpow_le_rpow ht.1 ht.2 hr0.le
  have hkr := compModulus_rpow hq0 hr0.ne' (Set.Ioo_subset_Ico_self hk)
  have hbase_ge : k ^ q ≤ 1 - (compModulus r q k) ^ r * t ^ r := by
    rw [hkr]; nlinarith [rpow_lt_one_Ioo hq0 hk]
  have hpow_le : (1 - (compModulus r q k) ^ r * t ^ r) ^ (-(1 - 1 / q)) ≤ k ^ (1 - q) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (rpow_pos_Ioo hk) hbase_ge
      (neg_nonpos.mpr (sub_pos.mpr ((div_lt_one hq0).mpr hq)).le)
    rw [← Real.rpow_mul hk.1.le] at h1
    rwa [show q * -(1 - 1 / q) = 1 - q by field_simp [hq0.ne']; ring] at h1
  have hmul_pow : k ^ (q - 1) * k ^ (1 - q) = 1 := by rw [← Real.rpow_add hk.1]; simp
  calc k ^ (q - 1) * ((1 - t ^ r) ^ (-(1 / p)) *
        (1 - (compModulus r q k) ^ r * t ^ r) ^ (-(1 - 1 / q)))
      = (1 - t ^ r) ^ (-(1 / p)) *
          (k ^ (q - 1) * (1 - (compModulus r q k) ^ r * t ^ r) ^ (-(1 - 1 / q))) := by ring
    _ ≤ (1 - t ^ r) ^ (-(1 / p)) * (k ^ (q - 1) * k ^ (1 - q)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpow_le (Real.rpow_pos_of_pos hk.1 _).le)
          (Real.rpow_nonneg (by linarith) _)
    _ = (1 - t ^ r) ^ (-(1 / p)) := by rw [hmul_pow, mul_one]

private lemma tendsto_legendreExpr_nhdsGT_zero {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) :
    Tendsto (legendreExpr p q r) (𝓝[>] 0)
      (𝓝 ((piPQ p q / (2 * r)) * ProbabilityTheory.beta (1 / conjExp p + 1 / q) (1 / r))) := by
  have ⟨hq0, hr0⟩ : 0 < q ∧ 0 < r := ⟨by linarith, by linarith⟩
  have hmain := (tendsto_KPQR_nhdsGT_zero hp hq hr).mul (tendsto_EPQRComp_nhdsGT_zero hp hq hr)
  have hrem : Tendsto (fun k : ℝ ↦ (EPQR p q r k - KPQR p q r k) * KPQRComp p r q k)
      (𝓝[>] 0) (𝓝 0) := by
    have hbound : Tendsto (fun k : ℝ ↦ ‖(piPQ p r / 2) * k * KPQR p q r k‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((tendsto_const_nhds (x := piPQ p r / 2)).mul
        (tendsto_id.mono_left nhdsWithin_le_nhds)).mul (tendsto_KPQR_nhdsGT_zero hp hq hr)).norm
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with k hk
    have hK_pos := KPQR_pos hp hq0 r (Set.Ioo_subset_Ico_self hk)
    have hK'_pos := KPQR_pos hp hr0 q (Set.Ioo_subset_Ico_self (compModulus_mem_Ioo hq0 hr0 hk))
    rw [Real.norm_eq_abs, abs_mul, KPQRComp_def, abs_of_pos hK'_pos, Real.norm_eq_abs,
      abs_of_pos (mul_pos (mul_pos (half_pos (piPQ_pos hp hr0)) hk.1) hK_pos)]
    calc |EPQR p q r k - KPQR p q r k| * KPQR p r q (compModulus r q k)
        ≤ (k ^ q * KPQR p q r k) * KPQRComp p r q k :=
          mul_le_mul_of_nonneg_right (abs_EPQR_sub_KPQR_le hp hq hr hk) hK'_pos.le
      _ = (k ^ (q - 1) * KPQRComp p r q k) * k * KPQR p q r k := by
          rw [← rpow_mul_sub_one q hk.1.ne']; ring
      _ ≤ (piPQ p r / 2) * k * KPQR p q r k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (rpow_mul_KPQRComp_le hp hq hr hk) hk.1.le) hK_pos.le
  have hfn : (fun k : ℝ ↦ KPQR p q r k * EPQRComp p r q k +
      (EPQR p q r k - KPQR p q r k) * KPQRComp p r q k) = legendreExpr p q r := by
    ext k; rw [legendreExpr_def]; ring
  have hsum := hmain.add hrem
  rw [hfn] at hsum; convert hsum using 2; ring

/-- Theorem 5.5 (`\label{thm:3para}`, Eq. `\eqref{eq:LR3para}`): three-parameter Legendre-type
relation for generalized complete elliptic integrals. -/
theorem legendre_relation_three_param {p q r k : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hk : k ∈ Set.Ioo 0 1) :
    legendreExpr p q r k =
      (piPQ p q / (2 * r)) * ProbabilityTheory.beta (1 / conjExp p + 1 / q) (1 / r) :=
  tendsto_nhds_unique (tendsto_of_const_on_Ioo fun _ hx ↦ legendreExpr_const hp hq hr hx hk)
    (tendsto_legendreExpr_nhdsGT_zero hp hq hr)

/-- Positivity $L(k) > 0$ for $p, q, r > 1$ and $k \in (0, 1)$. -/
theorem legendreExpr_pos {p q r k : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hk : k ∈ Set.Ioo 0 1) :
    0 < legendreExpr p q r k := by
  rw [legendre_relation_three_param hp hq hr hk]
  exact mul_pos (div_pos (piPQ_pos hp (zero_lt_one.trans hq)) (by positivity))
    (ProbabilityTheory.beta_pos
      (add_pos (one_div_pos.mpr (conjExp_pos hp)) (one_div_pos.mpr (zero_lt_one.trans hq)))
      (one_div_pos.mpr (zero_lt_one.trans hr)))

/-- Non-vanishing $L(k) \ne 0$ for $p, q, r > 1$ and $k \in (0, 1)$ (Theorem 5.5). -/
theorem legendreExpr_ne_zero {p q r k : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hk : k ∈ Set.Ioo 0 1) :
    legendreExpr p q r k ≠ 0 :=
  (legendreExpr_pos hp hq hr hk).ne'

private lemma KPQR_eq_of_legendreAlpha_eq_zero {p q r k : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hr : 1 < r) (hα : legendreAlpha p q r = 0) (hk : k ∈ Set.Ioo 0 1) :
    KPQR p q r k = (piPQ p q / 2) * (compModulus r q k) ^ (-(r / q)) := by
  have ⟨hq0, hr0⟩ : 0 < q ∧ 0 < r := ⟨by linarith, by linarith⟩
  let g : ℝ → ℝ := fun t ↦ (compModulus r q t) ^ (r / q) * KPQR p q r t
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g 0 t := fun t ht ↦ by
    have ht'0 := compModulus_pos (r := r) hq0 (Set.Ioo_subset_Ico_self ht)
    refine (((hasDerivAt_compModulus hq0 hr0 ht).rpow_const (p := r / q) (Or.inl ht'0.ne')).mul
      (hasDerivAt_KPQR hp hq hr ht)).congr_deriv ?_
    have hpow : (compModulus r q t) ^ (r - 1) * (compModulus r q t) ^ (r / q) =
        (compModulus r q t) ^ (r / q - 1) * (compModulus r q t) ^ r := by
      rw [← Real.rpow_add ht'0, ← Real.rpow_add ht'0]; congr 1; ring
    rw [hα]; field_simp [hq0.ne', hr0.ne', ht.1.ne', (Real.rpow_pos_of_pos ht'0 _).ne',
      (Real.rpow_pos_of_pos ht'0 _).ne']
    rw [show (r - q) / q = r / q - 1 by field_simp [hq0.ne'], hpow]
    linear_combination -1 * ((compModulus r q t) ^ (r / q - 1) * (compModulus r q t) ^ r) *
      KPQR p q r t * (by rw [mul_comm]; exact rpow_mul_sub_one q ht.1.ne' : t ^ (q - 1) * t = t ^ q)
  have hg_const : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g t = g k := fun t ht ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (0 : ℝ) 1).isPreconnected
      (fun _ hs ↦ (hg_deriv _ hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hg_deriv s hs).deriv) ht hk
  have htend_g : Tendsto g (𝓝[>] 0) (𝓝 (piPQ p q / 2)) := by
    have h1 : Tendsto (fun t : ℝ ↦ (compModulus r q t) ^ (r / q)) (𝓝[>] 0) (𝓝 1) := by
      let f1 : ℝ → ℝ := fun t ↦ (1 - t ^ q) ^ (1 / q)
      have h0 : f1 0 = 1 := by simp [f1, Real.zero_rpow hq0.ne']
      have hne0 : (1 : ℝ) - (0 : ℝ) ^ q ≠ 0 := by simp [Real.zero_rpow hq0.ne']
      refine (((by rw [← h0]; exact (((continuousAt_const.sub (continuousAt_id.rpow_const
        (Or.inr hq0.le))).rpow_const (Or.inl hne0)).tendsto).mono_left nhdsWithin_le_nhds :
        Tendsto f1 (𝓝[>] 0) (𝓝 1))).congr' ?_)
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      dsimp only [f1]
      rw [compModulus_def, ← Real.rpow_mul (sub_pos.mpr (rpow_lt_one_Ioo hq0 ht)).le]
      congr 1; field_simp [hq0.ne', hr0.ne']
    simpa using h1.mul (tendsto_KPQR_nhdsGT_zero hp hq hr)
  have hgk := tendsto_nhds_unique (tendsto_of_const_on_Ioo hg_const) htend_g
  have hk'0 := compModulus_pos (r := r) hq0 (Set.Ioo_subset_Ico_self hk)
  calc KPQR p q r k = ((compModulus r q k) ^ (-(r / q)) * (compModulus r q k) ^ (r / q)) *
        KPQR p q r k := by rw [← Real.rpow_add hk'0, neg_add_cancel, Real.rpow_zero, one_mul]
    _ = (piPQ p q / 2) * (compModulus r q k) ^ (-(r / q)) := by
        rw [mul_assoc, ← hgk]; dsimp only [g]; ring

/-- Theorem 5.5 (linear dependence criterion): $y_1$ and $y_2$ are linearly dependent on
$(0, 1)$ if and only if $\alpha = 0$, i.e., $1/q + 1/r = 1/p$. -/
theorem legendre_y1_y2_linearDependent_iff {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) :
    (∃ c₁ c₂ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
      ∀ k ∈ Set.Ioo (0 : ℝ) 1, c₁ * legendreY₁ p q r k + c₂ * legendreY₂ p q r k = 0) ↔
    legendreAlpha p q r = 0 := by
  have ⟨hq0, hr0⟩ : 0 < q ∧ 0 < r := ⟨by linarith, by linarith⟩
  constructor
  · rintro ⟨c₁, c₂, hne, hlin⟩
    let k₀ : ℝ := 1 / 2
    have hk_half : k₀ ∈ Set.Ioo 0 1 := ⟨by norm_num [k₀], by norm_num [k₀]⟩
    have hval := hlin k₀ hk_half
    have hev : (fun k : ℝ ↦ c₁ * legendreY₁ p q r k + c₂ * legendreY₂ p q r k) =ᶠ[𝓝 k₀]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hk_half.1 hk_half.2] with k hk; exact hlin k hk
    have hd_zero := (Filter.EventuallyEq.deriv_eq hev).trans (deriv_const k₀ (0 : ℝ))
    obtain ⟨hy1_d, _, _⟩ := legendreY₁_ode hp hq hr hk_half
    obtain ⟨hy2_d, _, _⟩ := legendreY₂_ode hp hq hr hk_half
    change deriv ((fun k ↦ c₁ * legendreY₁ p q r k) + (fun k ↦ c₂ * legendreY₂ p q r k)) k₀ = 0
      at hd_zero
    rw [deriv_add (hy1_d.const_mul c₁) (hy2_d.const_mul c₂),
      deriv_const_mul c₁ hy1_d, deriv_const_mul c₂ hy2_d] at hd_zero
    have hW_zero : wronskian (legendreY₁ p q r) (legendreY₂ p q r) k₀ = 0 := by
      rw [wronskian_def]
      rcases hne with hc1 | hc2
      · apply mul_left_cancel₀ hc1
        linear_combination deriv (legendreY₂ p q r) k₀ * hval - legendreY₂ p q r k₀ * hd_zero
      · apply mul_left_cancel₀ hc2
        linear_combination legendreY₁ p q r k₀ * hd_zero - deriv (legendreY₁ p q r) k₀ * hval
    rw [wronskian_legendreY₁_legendreY₂_eq_legendreExpr hp hq hr hk_half] at hW_zero
    have hk'0 := compModulus_pos (r := r) hq0 (Set.Ioo_subset_Ico_self hk_half)
    have hnum := (div_eq_zero_iff.mp hW_zero).resolve_right
      (mul_ne_zero (Real.rpow_pos_of_pos hk_half.1 _).ne' (Real.rpow_pos_of_pos hk'0 _).ne')
    have hnum' : legendreAlpha p q r * q * legendreExpr p q r k₀ = 0 := by linarith
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hnum').resolve_right
      (legendreExpr_ne_zero hp hq hr hk_half))).resolve_right hq0.ne'
  · intro hα
    refine ⟨piPQ p r, -piPQ p q, Or.inl (piPQ_pos hp hr0).ne', fun k hk ↦ ?_⟩
    have hK1 := KPQR_eq_of_legendreAlpha_eq_zero hp hq hr hα hk
    have hK2 := KPQR_eq_of_legendreAlpha_eq_zero hp hr hq
      (by rwa [legendreAlpha_swap]) (compModulus_mem_Ioo hq0 hr0 hk)
    rw [compModulus_compModulus hq0 hr0 (Set.Ioo_subset_Ico_self hk)] at hK2
    have hα_rel : 1 / p = 1 / q + 1 / r := by rw [legendreAlpha_def] at hα; linarith
    have hexp_k : (q / p - 1) + -(q / r) = 0 := by
      rw [show q / p - 1 = q * (1 / p) - 1 by ring, hα_rel]; field_simp [hq0.ne', hr0.ne']; ring
    have hexp_k' : 1 - r / p = -(r / q) := by
      rw [show 1 - r / p = 1 - r * (1 / p) by ring, hα_rel]; field_simp [hq0.ne', hr0.ne']; ring
    rw [legendreY₁_def, legendreY₂_def, KPQRComp_def, hK1, hK2]
    calc piPQ p r * ((piPQ p q / 2) * (compModulus r q k) ^ (-(r / q))) +
          -piPQ p q * (k ^ (q / p - 1) * (compModulus r q k) ^ (1 - r / p) *
            ((piPQ p r / 2) * k ^ (-(q / r))))
        = piPQ p r * (piPQ p q / 2) * (compModulus r q k) ^ (-(r / q)) -
            piPQ p q * (piPQ p r / 2) * (k ^ (q / p - 1) * k ^ (-(q / r))) *
              (compModulus r q k) ^ (1 - r / p) := by ring
      _ = 0 := by rw [← Real.rpow_add hk.1, hexp_k, Real.rpow_zero, hexp_k']; ring

/-- Corollary 5.7 (two parameters): Legendre-type relation for $K_{p,q}(k)$ and $E_{p,q}(k)$. -/
theorem legendre_relation_two_param {p q k : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hk : k ∈ Set.Ioo 0 1) :
    EPQ p q k * KPQ p q (compModulus q q k) + KPQ p q k * EPQ p q (compModulus q q k) -
      KPQ p q k * KPQ p q (compModulus q q k) =
      (piPQ p q / (2 * q)) * ProbabilityTheory.beta (1 / conjExp p + 1 / q) (1 / q) := by
  simpa only [KPQ_def, EPQ_def, KPQRComp_def, EPQRComp_def, legendreExpr_def] using
    legendre_relation_three_param hp hq hq hk

/-- Corollary 5.8 (one parameter, Eq. `\eqref{eq:LR1para}`): Legendre-type relation for $K_p(k)$
and $E_p(k)$. -/
theorem legendre_relation_one_param {p k : ℝ} (hp : 1 < p) (hk : k ∈ Set.Ioo 0 1) :
    EP p k * KP p (compModulus p p k) + KP p k * EP p (compModulus p p k) -
      KP p k * KP p (compModulus p p k) =
      Real.piP p / 2 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h := legendre_relation_two_param hp hp hk
  have h1 : 1 / conjExp p + 1 / p = 1 := by linarith [one_div_add_one_div_conjExp hp0.ne']
  simp only [KP_def, EP_def, KPQ_def, EPQ_def] at h ⊢
  rw [h, h1, ProbabilityTheory.beta_one_left (one_div_pos.mpr hp0), piPQ_self_eq_piP hp]
  field_simp [hp0.ne']

/-- Corollary 5.8 ($p = 2$, Eq. `\eqref{eq:CLR}`): recovery of the classical Legendre relation. -/
theorem legendre_relation_classical {k : ℝ} (hk : k ∈ Set.Ioo 0 1) :
    TauCeti.Real.legendreEc k * TauCeti.Real.legendreK √(1 - k ^ 2) +
      TauCeti.Real.legendreK k * TauCeti.Real.legendreEc √(1 - k ^ 2) -
      TauCeti.Real.legendreK k * TauCeti.Real.legendreK √(1 - k ^ 2) = π / 2 := by
  have h := legendre_relation_one_param (by norm_num : (1 : ℝ) < 2) hk
  have hc : compModulus 2 2 k = √(1 - k ^ 2) := by
    rw [compModulus_def, Real.sqrt_eq_rpow]; norm_num
  simpa only [KP_def, EP_def, hc, KPQR_two, EPQR_two, Real.piP_two] using h

/-- Normalized first solution $z_1(k) = k^{1 - q/(2p)} (k')^{(r/2)(1/p + 1/r^*)} K_{p,q,r}(k)$
(Remark 5.9). -/
def legendreZ₁ (p q r k : ℝ) : ℝ :=
  k ^ (1 - q / (2 * p)) * (compModulus r q k) ^ ((r / 2) * (1 / p + 1 / conjExp r)) *
    KPQR p q r k

theorem legendreZ₁_def (p q r k : ℝ) :
    legendreZ₁ p q r k =
      k ^ (1 - q / (2 * p)) * (compModulus r q k) ^ ((r / 2) * (1 / p + 1 / conjExp r)) *
        KPQR p q r k := rfl

/-- Normalized second solution $z_2(k) = k^{q/(2p)} (k')^{(r/2)(1/p^* + 1/r)} K'_{p,r,q}(k)$
(Remark 5.9). -/
def legendreZ₂ (p q r k : ℝ) : ℝ :=
  k ^ (q / (2 * p)) * (compModulus r q k) ^ ((r / 2) * (1 / conjExp p + 1 / r)) *
    KPQRComp p r q k

theorem legendreZ₂_def (p q r k : ℝ) :
    legendreZ₂ p q r k =
      k ^ (q / (2 * p)) * (compModulus r q k) ^ ((r / 2) * (1 / conjExp p + 1 / r)) *
        KPQRComp p r q k := rfl

/-- Remark 5.9: $W(z_1, z_2; k) = -\alpha q L(k)$ on $(0, 1)$. -/
theorem wronskian_legendreZ₁_legendreZ₂ {p q r k : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hk : k ∈ Set.Ioo 0 1) :
    wronskian (legendreZ₁ p q r) (legendreZ₂ p q r) k =
      -(legendreAlpha p q r * q * legendreExpr p q r k) := by
  have ⟨hp0, hq0, hr0⟩ : 0 < p ∧ 0 < q ∧ 0 < r := ⟨by linarith, by linarith, by linarith⟩
  have hk'0 := compModulus_pos (r := r) hq0 (Set.Ioo_subset_Ico_self hk)
  let u : ℝ → ℝ := fun t ↦
    t ^ (1 - q / (2 * p)) * (compModulus r q t) ^ ((r / 2) * (1 / p + 1 / conjExp r))
  obtain ⟨hy1_d, _, _⟩ := legendreY₁_ode hp hq hr hk
  obtain ⟨hy2_d, _, _⟩ := legendreY₂_ode hp hq hr hk
  have hz1_ev : legendreZ₁ p q r =ᶠ[𝓝 k] u * legendreY₁ p q r := Eventually.of_forall fun _ ↦ rfl
  have hz2_ev : legendreZ₂ p q r =ᶠ[𝓝 k] u * legendreY₂ p q r := by
    filter_upwards [Ioo_mem_nhds hk.1 hk.2] with t ht
    have ht' := compModulus_pos (r := r) hq0 (Set.Ioo_subset_Ico_self ht)
    have hexp2 : (r / 2) * (1 / p + 1 / conjExp r) + (1 - r / p) =
        (r / 2) * (1 / conjExp p + 1 / r) := by
      rw [← one_sub_one_div_eq_one_div_conjExp hp0.ne',
        ← one_sub_one_div_eq_one_div_conjExp hr0.ne']; field_simp [hp0.ne', hr0.ne']; ring
    rw [legendreZ₂_def, Pi.mul_apply, legendreY₂_def]
    calc t ^ (q / (2 * p)) * (compModulus r q t) ^ ((r / 2) * (1 / conjExp p + 1 / r)) *
          KPQRComp p r q t
        = (t ^ (1 - q / (2 * p)) * t ^ (q / p - 1)) *
            ((compModulus r q t) ^ ((r / 2) * (1 / p + 1 / conjExp r)) *
              (compModulus r q t) ^ (1 - r / p)) * KPQRComp p r q t := by
          rw [← Real.rpow_add ht.1, show (1 - q / (2 * p)) + (q / p - 1) = q / (2 * p) by ring,
            ← Real.rpow_add ht', hexp2]
      _ = u t * (t ^ (q / p - 1) * (compModulus r q t) ^ (1 - r / p) * KPQRComp p r q t) := by
          dsimp only [u]; ring
  have hW_eq : wronskian (legendreZ₁ p q r) (legendreZ₂ p q r) k =
      wronskian (u * legendreY₁ p q r) (u * legendreY₂ p q r) k := by
    rw [wronskian_def, wronskian_def, hz1_ev.self_of_nhds, hz2_ev.self_of_nhds,
      Filter.EventuallyEq.deriv_eq hz1_ev, Filter.EventuallyEq.deriv_eq hz2_ev]
  have hu_sq : u k ^ 2 = k ^ (2 - q / p) * (compModulus r q k) ^ (r / p + r - 1) := by
    have hexp2 : 2 * ((r / 2) * (1 / p + 1 / conjExp r)) = r / p + r - 1 := by
      rw [← one_sub_one_div_eq_one_div_conjExp hr0.ne']; field_simp [hp0.ne', hr0.ne']; ring
    dsimp only [u]
    rw [mul_pow, ← Real.rpow_natCast (k ^ _), ← Real.rpow_mul hk.1.le,
      ← Real.rpow_natCast ((compModulus r q k) ^ _), ← Real.rpow_mul hk'0.le]
    push_cast
    rw [mul_comm _ (2 : ℝ), show 2 * (1 - q / (2 * p)) = 2 - q / p by ring,
      mul_comm _ (2 : ℝ), hexp2]
  rw [hW_eq, wronskian_mul_left (hasDerivAt_rpow_mul_compModulus hq0 hr0 hk)
    hy1_d.hasDerivAt hy2_d.hasDerivAt, hu_sq,
    wronskian_legendreY₁_legendreY₂_eq_legendreExpr hp hq hr hk]
  exact mul_div_cancel₀ (-(legendreAlpha p q r * q * legendreExpr p q r k))
    (mul_ne_zero (Real.rpow_pos_of_pos hk.1 _).ne' (Real.rpow_pos_of_pos hk'0 _).ne')

/-- Remark 5.9: the normalized Wronskian $W(z_1, z_2; k)$ is constant on $(0, 1)$. -/
theorem normalizedWronskian_const {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) :
    ∃ W₀ : ℝ, ∀ k ∈ Set.Ioo (0 : ℝ) 1,
      wronskian (legendreZ₁ p q r) (legendreZ₂ p q r) k = W₀ := by
  refine ⟨-(legendreAlpha p q r * q *
    ((piPQ p q / (2 * r)) * ProbabilityTheory.beta (1 / conjExp p + 1 / q) (1 / r))),
    fun k hk ↦ ?_⟩
  rw [wronskian_legendreZ₁_legendreZ₂ hp hq hr hk, legendre_relation_three_param hp hq hr hk]

/-- Refutation of the unscaled Remark 5.9 formula (`arxiv_2024jacobi3para.tex:1434`): for
$p, q, r > 1$, $k \in (0, 1)$, and $\alpha = 1/q + 1/r - 1/p \ne 0$, one always has
$W(z_1, z_2; k) \ne -\alpha L(k)$ because $W(z_1, z_2; k) = -\alpha q L(k)$ and $q > 1$. -/
theorem wronskian_legendreZ₁_legendreZ₂_ne_tex {p q r k : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hr : 1 < r) (hk : k ∈ Set.Ioo (0 : ℝ) 1) (hα : legendreAlpha p q r ≠ 0) :
    wronskian (legendreZ₁ p q r) (legendreZ₂ p q r) k ≠
      -(legendreAlpha p q r * legendreExpr p q r k) := by
  rw [wronskian_legendreZ₁_legendreZ₂ hp hq hr hk]
  intro heq
  have hL : legendreExpr p q r k ≠ 0 := legendreExpr_ne_zero hp hq hr hk
  have hmul : legendreAlpha p q r * (q - 1) * legendreExpr p q r k = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h1 | hL0
  · rcases mul_eq_zero.mp h1 with hα0 | hq1
    · exact hα hα0
    · linarith
  · exact hL hL0

/-- Concrete disproof ($p = q = r = 2$, $k = 1/2$) of the literal Remark 5.9 statement
$W(z_1, z_2; k) = -\alpha L(k)$ (`arxiv_2024jacobi3para.tex:1434`). -/
theorem remark5_9_literal_disproof :
    ¬ (∀ p q r : ℝ, 1 < p → 1 < q → 1 < r → ∀ k ∈ Set.Ioo (0 : ℝ) 1,
      wronskian (legendreZ₁ p q r) (legendreZ₂ p q r) k =
        -(legendreAlpha p q r * legendreExpr p q r k)) := by
  intro hall
  have hα : legendreAlpha 2 2 2 ≠ 0 := by rw [legendreAlpha_def]; norm_num
  exact wronskian_legendreZ₁_legendreZ₂_ne_tex (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ hα
    (hall 2 2 2 (by norm_num) (by norm_num) (by norm_num) (1 / 2) ⟨by norm_num, by norm_num⟩)

end Papers.arxiv_2510_11443
