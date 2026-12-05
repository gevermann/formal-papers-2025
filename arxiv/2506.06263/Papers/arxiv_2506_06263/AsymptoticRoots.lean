module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Galligo, Joseph Najnudel, Truong Vu,
   "Dynamics of rotationally invariant polynomial root sets under iterated differentiations",
   arXiv:2506.06263, https://arxiv.org/abs/2506.06263. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2506_06263.RadialRootBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real


/-!
# Asymptotic Radial Root Bounds Under Iterated Differentiation

Formalization under standard Lean axioms of the iterated $m$-th derivative radial root sequence
$r^{(n, m, \ell)}$, its telescopic and exponential upper/lower bounds, the intermediate
$(\ell m - q)$-th derivative radial sequence $r^{(n, m, \ell - q/m)}$, and the asymptotic root
characterization of $P_{n, m_n}^{(\lfloor n m_n t \rfloor)}$ for fixed $t \in (0, 1)$
(Lemma 4.6).

## Main declarations

- `Papers.arxiv_2506_06263.iteratedMDerivRadii`,
  `Papers.arxiv_2506_06263.derivative_mul_m_radialPoly_eq`: iterated $m$-th derivative radial
  tuples $r^{(n, m, \ell)}$ and exact factorization of $(d/dz)^{\ell m} P_{n, m}$.
- `Papers.arxiv_2506_06263.iteratedMDerivRadii_upper_bound`,
  `Papers.arxiv_2506_06263.iteratedMDerivRadii_upper_bound_exp`,
  `Papers.arxiv_2506_06263.iteratedMDerivRadii_lower_bound`,
  `Papers.arxiv_2506_06263.iteratedMDerivRadii_lower_bound_exp`: telescopic upper and lower
  bounds on $r_j^{(n, m, \ell)}$ and their exponential specializations for
  $\gamma = e^{3 m^{-1} \log n}$.
- `Papers.arxiv_2506_06263.fractionalStepRadii`,
  `Papers.arxiv_2506_06263.derivative_sub_radialPoly_eq`,
  `Papers.arxiv_2506_06263.fractionalStepRadii_le_and_ge`,
  `Papers.arxiv_2506_06263.fractionalStepRadii_bounds_exp`: intermediate $(\ell m - q)$-th
  derivative radial tuples, factorization, interlacing sandwich, and exponential bounds.
- `Papers.arxiv_2506_06263.etaSeq`, `Papers.arxiv_2506_06263.antitoneOn_etaSeq`,
  `Papers.arxiv_2506_06263.tendsto_etaSeq_zero`,
  `Papers.arxiv_2506_06263.exists_asymptotic_derivative_roots`: decreasing error sequence
  $(\eta_j)_{j \ge 4}$ and asymptotic root representation of
  $P_{n, m_n}^{(\lfloor n m_n t \rfloor)}$ (Lemma 4.6).
-/

public section

noncomputable section

open Filter Polynomial Set Topology
open scoped Topology

namespace Papers.arxiv_2506_06263

/-! ### Iterated $m$-th derivative radial sequence $r^{(n, m, \ell)}$ -/

section IteratedMDeriv

/-- Iterated $m$-th derivative radial tuple $r^{(n, m, \ell)}$ of length $n - \ell$ obtained by
applying `mthDerivRadialRadii` $\ell$ times to $r \in \mathrm{PosOrderedTuple}\,n$. -/
def iteratedMDerivRadii {n m : ℕ} (hm : 1 ≤ m) (r : PosOrderedTuple n) :
    (l : ℕ) → l + 1 ≤ n → PosOrderedTuple (n - l)
  | 0, _ => r
  | l + 1, hln =>
    mthDerivRadialRadii (by omega : 2 ≤ n - l) hm (iteratedMDerivRadii hm r l (by omega))

/-- Step `0` of `iteratedMDerivRadii` returns the initial tuple `r`. -/
@[simp, grind =]
theorem iteratedMDerivRadii_zero {n m : ℕ} (hm : 1 ≤ m) (r : PosOrderedTuple n)
    (h0n : 0 + 1 ≤ n) :
    iteratedMDerivRadii hm r 0 h0n = r := (rfl)

/-- Recursive step of `iteratedMDerivRadii` from `l` to `l + 1`. -/
@[simp, grind =]
theorem iteratedMDerivRadii_succ {n m : ℕ} (hm : 1 ≤ m) (r : PosOrderedTuple n)
    (l : ℕ) (hln : (l + 1) + 1 ≤ n) :
    iteratedMDerivRadii hm r (l + 1) hln =
      mthDerivRadialRadii (by omega : 2 ≤ n - l) hm (iteratedMDerivRadii hm r l (by omega)) :=
  (rfl)

private lemma iterate_derivative_C_mul {R : Type*} [CommRing R] (k : ℕ) (a : R) (p : R[X]) :
    (derivative^[k]) (C a * p) = C a * (derivative^[k]) p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, derivative_C_mul]

private lemma factorial_div_mul_factorial_div {a b c : ℕ} (hcb : c ≤ b) (hba : b ≤ a) :
    (Nat.factorial a / Nat.factorial b) * (Nat.factorial b / Nat.factorial c) =
      Nat.factorial a / Nat.factorial c := by
  have h1 : Nat.factorial b ∣ Nat.factorial a := Nat.factorial_dvd_factorial hba
  have h2 : Nat.factorial c ∣ Nat.factorial b := Nat.factorial_dvd_factorial hcb
  rcases h1 with ⟨k₁, hk₁⟩
  rcases h2 with ⟨k₂, hk₂⟩
  have hck2_pos : 0 < Nat.factorial c * k₂ := hk₂ ▸ Nat.factorial_pos b
  have hc_pos : 0 < Nat.factorial c := Nat.factorial_pos c
  rw [hk₁, hk₂, Nat.mul_div_cancel_left _ hck2_pos, Nat.mul_div_cancel_left _ hc_pos]
  conv_rhs => rw [mul_assoc (Nat.factorial c)]
  rw [Nat.mul_div_cancel_left _ hc_pos, mul_comm]

/-- Exact factorization of the $(\ell m)$-th derivative of $P_{n, m}$:
$$(d/dz)^{\ell m} P_{n, m}(z) = \frac{(nm)!}{((n-\ell)m)!}
\prod_{j=1}^{n-\ell} (z^m - (r_j^{(n, m, \ell)})^m).$$ -/
theorem derivative_mul_m_radialPoly_eq {n m : ℕ} (hm : 1 ≤ m) (r : PosOrderedTuple n)
    {l : ℕ} (hln : l + 1 ≤ n) :
    (derivative^[l * m]) (radialPoly n m r.1) =
      C ((Nat.factorial (n * m) / Nat.factorial ((n - l) * m) : ℕ) : ℂ) *
        radialPoly (n - l) m (iteratedMDerivRadii hm r l hln).1 := by
  induction l with
  | zero =>
    simp [Nat.div_self (Nat.factorial_pos (n * m))]
  | succ l ih =>
    have hmul : (l + 1) * m = m + l * m := by ring
    rw [hmul, Function.iterate_add_apply, ih (by omega), iterate_derivative_C_mul,
      iteratedMDerivRadii_succ,
      derivative_m_radialPoly_eq (by omega : 2 ≤ n - l) hm (iteratedMDerivRadii hm r l (by omega)),
      ← mul_assoc, ← map_mul]
    congr 2
    have hsub : n - (l + 1) = n - l - 1 := by omega
    rw [hsub]
    norm_cast
    exact factorial_div_mul_factorial_div
      (Nat.mul_le_mul_right m (by omega)) (Nat.mul_le_mul_right m (by omega))

/-- Telescopic upper bound on $r_j^{(n, m, \ell)}$ for $1 \le \ell \le n - 1$:
$$r_j^{(n, m, \ell)} \le \frac{j + 1}{(j + \ell + 1)(1 - \alpha^m)^\ell} r_{j + \ell}$$
in 1-indexed notation (`j.val + 1` in Lean). -/
theorem iteratedMDerivRadii_upper_bound {n m l : ℕ} (hm : 1 ≤ m) (hl1 : 1 ≤ l)
    (hln : l + 1 ≤ n) (r : PosOrderedTuple n) (rUpper : StrictOrderedPosTuple n)
    (hr : ∀ j : Fin n, r.1 j ≤ rUpper.1 j) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hα : ∀ j : Fin (n - 1),
      rUpper.1 ⟨j.val, by omega⟩ / rUpper.1 ⟨j.val + 1, by omega⟩ ≤ α)
    (j : Fin (n - l)) :
    (iteratedMDerivRadii hm r l hln).1 j ≤
      (((j.val + 2 : ℕ) : ℝ) / (((j.val + l + 2 : ℕ) : ℝ) * (1 - α ^ m) ^ l)) *
        rUpper.1 ⟨j.val + l, by omega⟩ := by
  have hαm0 : 0 ≤ α ^ m := pow_nonneg hα0 m
  have hαm1 : α ^ m < 1 := pow_lt_one₀ hα0 hα1 (by omega)
  have h1αm : 0 < 1 - α ^ m := sub_pos.mpr hαm1
  induction l with
  | zero => omega
  | succ l ih =>
    rcases eq_or_ne l 0 with rfl | hl0
    · rw [iteratedMDerivRadii_succ, iteratedMDerivRadii_zero]
      have hub := mthDerivRadialRadii_upper_bound (by omega : 2 ≤ n - 0) hm r rUpper hr
        hα0 hα1 hα j
      refine hub.trans ?_
      rw [pow_one]
      refine mul_le_mul_of_nonneg_right (min_le_right 1 _) (rUpper.2.2 _).le
    · have hl1' : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
      let coeff : ℕ → ℝ := fun k ↦
        ((k + 2 : ℕ) : ℝ) / (((k + l + 2 : ℕ) : ℝ) * (1 - α ^ m) ^ l)
      have hcoeff_pos : ∀ k : ℕ, 0 < coeff k := fun k ↦ by
        dsimp [coeff]; positivity
      have hcoeff_strictMono : StrictMono coeff := fun k₁ k₂ hk ↦ by
        dsimp [coeff]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hpow_pos : 0 < (1 - α ^ m) ^ l := pow_pos h1αm l
        have hnat : (k₁ + 2) * (k₂ + l + 2) < (k₂ + 2) * (k₁ + l + 2) := by nlinarith
        have hreal : ((k₁ + 2 : ℕ) : ℝ) * ((k₂ + l + 2 : ℕ) : ℝ) <
            ((k₂ + 2 : ℕ) : ℝ) * ((k₁ + l + 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        nlinarith
      let uTuple : StrictOrderedPosTuple (n - l) :=
        ⟨fun k : Fin (n - l) ↦ coeff k.val * rUpper.1 ⟨k.val + l, by omega⟩,
          ⟨fun k₁ k₂ hk ↦ mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
              (hcoeff_strictMono hk).le (rUpper.2.1 (Fin.mk_lt_mk.mpr (by omega)))
              (rUpper.2.2 _).le (hcoeff_pos _),
           fun k ↦ mul_pos (hcoeff_pos k.val) (rUpper.2.2 _)⟩⟩
      have hu_ratio : ∀ i : Fin ((n - l) - 1),
          uTuple.1 ⟨i.val, by omega⟩ / uTuple.1 ⟨i.val + 1, by omega⟩ ≤ α := by
        intro i
        rw [div_le_iff₀ (uTuple.2.2 _)]
        dsimp [uTuple]
        have hstep : rUpper.1 ⟨i.val + l, by omega⟩ ≤ α * rUpper.1 ⟨i.val + 1 + l, by omega⟩ := by
          have := (div_le_iff₀ (rUpper.2.2 _)).mp (hα ⟨i.val + l, by omega⟩)
          simpa [Nat.add_assoc, Nat.add_comm 1 l] using this
        calc coeff i.val * rUpper.1 ⟨i.val + l, by omega⟩
            ≤ coeff (i.val + 1) * (α * rUpper.1 ⟨i.val + 1 + l, by omega⟩) :=
              mul_le_mul (hcoeff_strictMono (by omega)).le hstep
                (rUpper.2.2 _).le (hcoeff_pos _).le
          _ = α * (coeff (i.val + 1) * rUpper.1 ⟨i.val + 1 + l, by omega⟩) := by ring
      rw [iteratedMDerivRadii_succ]
      have hub := mthDerivRadialRadii_upper_bound (by omega : 2 ≤ n - l) hm
        (iteratedMDerivRadii hm r l (by omega)) uTuple
        (fun k ↦ ih hl1' (by omega) hα k) hα0 hα1 hu_ratio j
      refine hub.trans ?_
      refine (mul_le_mul_of_nonneg_right (min_le_right 1 _) (uTuple.2.2 _).le).trans ?_
      dsimp [uTuple, coeff]
      have hd1 : (((j.val + 3 : ℕ) : ℝ)) ≠ 0 := by positivity
      have heq1 : ((j.val + 1 + 2 : ℕ) : ℝ) = ((j.val + 3 : ℕ) : ℝ) := by congr 1
      have heq2 : ((j.val + 1 + l + 2 : ℕ) : ℝ) = ((j.val + (l + 1) + 2 : ℕ) : ℝ) := by
        congr 1; omega
      have hidx : (⟨j.val + 1 + l, by omega⟩ : Fin n) = ⟨j.val + (l + 1), by omega⟩ := by
        ext; dsimp; omega
      rw [heq1, heq2, hidx]
      calc (((j.val + 2 : ℕ) : ℝ) / (((j.val + 3 : ℕ) : ℝ) * (1 - α ^ m))) *
              ((((j.val + 3 : ℕ) : ℝ) /
                (((j.val + (l + 1) + 2 : ℕ) : ℝ) * (1 - α ^ m) ^ l)) *
                rUpper.1 ⟨j.val + (l + 1), by omega⟩)
          = (((j.val + 2 : ℕ) : ℝ) /
              (((j.val + (l + 1) + 2 : ℕ) : ℝ) * ((1 - α ^ m) * (1 - α ^ m) ^ l))) *
              rUpper.1 ⟨j.val + (l + 1), by omega⟩ := by
            field_simp [hd1, h1αm.ne', (pow_pos h1αm l).ne']
        _ = (((j.val + 2 : ℕ) : ℝ) /
              (((j.val + (l + 1) + 2 : ℕ) : ℝ) * (1 - α ^ m) ^ (l + 1))) *
              rUpper.1 ⟨j.val + (l + 1), by omega⟩ := by
            rw [pow_succ']
      exact le_rfl

private lemma one_sub_mul_le_one_sub_pow_nat {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hmul : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hsq : 0 ≤ (n : ℝ) * x ^ 2 := by positivity
    linarith

/-- Exponential specialization of the upper bound on $r_j^{(n, m, \ell)}$ for $n \ge 2$ using
$\gamma = e^{3 m^{-1} \log n}$ (lines 774–787 of `Dynamicsofrootsets.tex`). -/
theorem iteratedMDerivRadii_upper_bound_exp {n m l : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hln : l + 1 ≤ n) (r : PosOrderedTuple n) (j : Fin (n - l)) :
    (iteratedMDerivRadii hm r l hln).1 j ≤
      (((j.val + 2 : ℕ) : ℝ) / ((j.val + l + 1 : ℕ) : ℝ)) *
        Real.exp (3 * (m : ℝ)⁻¹ * (n : ℝ) * Real.log (n : ℝ)) *
        r.1 ⟨j.val + l, by omega⟩ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  rcases eq_or_ne l 0 with rfl | hl0
  · rw [iteratedMDerivRadii_zero]
    have hfrac : (1 : ℝ) ≤ ((j.val + 2 : ℕ) : ℝ) / ((j.val + 0 + 1 : ℕ) : ℝ) := by
      rw [one_le_div (by positivity)]
      exact_mod_cast (by omega : j.val + 0 + 1 ≤ j.val + 2)
    have hexp : (1 : ℝ) ≤ Real.exp (3 * (m : ℝ)⁻¹ * (n : ℝ) * Real.log (n : ℝ)) :=
      Real.one_le_exp (by positivity)
    have hidx : (⟨j.val + 0, by omega⟩ : Fin n) = j := by ext; dsimp
    rw [hidx]
    calc r.1 j = 1 * 1 * r.1 j := by ring
      _ ≤ (((j.val + 2 : ℕ) : ℝ) / ((j.val + 0 + 1 : ℕ) : ℝ)) *
            Real.exp (3 * (m : ℝ)⁻¹ * (n : ℝ) * Real.log (n : ℝ)) * r.1 j :=
          mul_le_mul_of_nonneg_right (mul_le_mul hfrac hexp zero_le_one (by positivity))
            (r.2.2 j).le
  · have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
    let γ : ℝ := Real.exp (3 * (m : ℝ)⁻¹ * Real.log (n : ℝ))
    have hγ_gt1 : 1 < γ := Real.one_lt_exp_iff.mpr (by positivity)
    have hγ_pos : 0 < γ := zero_lt_one.trans hγ_gt1
    let rUpper : StrictOrderedPosTuple n :=
      ⟨fun i : Fin n ↦ r.1 i * γ ^ (i.val + 1),
        ⟨fun i₁ i₂ hi ↦ mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
            (r.2.1 hi.le) (pow_lt_pow_right₀ hγ_gt1 (by omega))
            (pow_pos hγ_pos _).le (r.2.2 i₂),
         fun i ↦ mul_pos (r.2.2 i) (pow_pos hγ_pos _)⟩⟩
    have hr_le : ∀ i : Fin n, r.1 i ≤ rUpper.1 i := fun i ↦ by
      dsimp [rUpper]
      exact le_mul_of_one_le_right (r.2.2 i).le (one_le_pow₀ hγ_gt1.le)
    have hα_pos : 0 < γ⁻¹ := inv_pos.mpr hγ_pos
    have hα_lt1 : γ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ_gt1
    have hratio : ∀ i : Fin (n - 1),
        rUpper.1 ⟨i.val, by omega⟩ / rUpper.1 ⟨i.val + 1, by omega⟩ ≤ γ⁻¹ := fun i ↦ by
      dsimp [rUpper]
      rw [div_le_iff₀ (mul_pos (r.2.2 _) (pow_pos hγ_pos _))]
      calc r.1 ⟨i.val, by omega⟩ * γ ^ (i.val + 1)
          ≤ r.1 ⟨i.val + 1, by omega⟩ * γ ^ (i.val + 1) :=
            mul_le_mul_of_nonneg_right (r.2.1 (Fin.mk_le_mk.mpr (by omega)))
              (pow_pos hγ_pos _).le
        _ = γ⁻¹ * (r.1 ⟨i.val + 1, by omega⟩ * γ ^ (i.val + 1 + 1)) := by
            calc r.1 ⟨i.val + 1, by omega⟩ * γ ^ (i.val + 1)
                = r.1 ⟨i.val + 1, by omega⟩ * (γ * γ⁻¹) * γ ^ (i.val + 1) := by
                    rw [mul_inv_cancel₀ hγ_pos.ne', mul_one]
              _ = γ⁻¹ * (r.1 ⟨i.val + 1, by omega⟩ * (γ * γ ^ (i.val + 1))) := by ring
              _ = γ⁻¹ * (r.1 ⟨i.val + 1, by omega⟩ * γ ^ (i.val + 1 + 1)) := by
                    rw [← pow_succ']
    have hub := iteratedMDerivRadii_upper_bound hm hl1 hln r rUpper hr_le hα_pos.le hα_lt1 hratio j
    have hγ_pow_m : γ⁻¹ ^ m = 1 / (n : ℝ) ^ 3 := by
      dsimp [γ]
      rw [← Real.exp_neg, ← Real.exp_nat_mul]
      have hexp_eq : (m : ℝ) * -(3 * (m : ℝ)⁻¹ * Real.log (n : ℝ)) =
          -((3 : ℕ) * Real.log (n : ℝ)) := by
        rw [Nat.cast_ofNat]
        field_simp [hm_pos.ne']
      rw [hexp_eq, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos, one_div]
    have hbern :
        ((j.val + l + 1 : ℕ) : ℝ) / ((j.val + l + 2 : ℕ) : ℝ) ≤ (1 - γ⁻¹ ^ m) ^ l := by
      rw [hγ_pow_m]
      have hx1 : 1 / (n : ℝ) ^ 3 ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := hn_gt1.le
        have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        nlinarith
      have h1x0 : 0 ≤ 1 - 1 / (n : ℝ) ^ 3 := sub_nonneg.mpr hx1
      have h1x1 : 1 - 1 / (n : ℝ) ^ 3 ≤ 1 := sub_le_self 1 (by positivity)
      have hpow_ge : (1 - 1 / (n : ℝ) ^ 3) ^ n ≤ (1 - 1 / (n : ℝ) ^ 3) ^ l :=
        pow_le_pow_of_le_one h1x0 h1x1 (by omega)
      have hb := one_sub_mul_le_one_sub_pow_nat hx1 n
      have hbn : 1 - 1 / (n : ℝ) ^ 2 ≤ 1 - (n : ℝ) * (1 / (n : ℝ) ^ 3) := by
        have : (n : ℝ) * (1 / (n : ℝ) ^ 3) = 1 / (n : ℝ) ^ 2 := by
          field_simp [hn_pos.ne']
        linarith
      have hjl_le_n2 : ((j.val + l + 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hnat : j.val + l + 2 ≤ n * n := by
          have : j.val + l + 1 ≤ n := by have := j.isLt; omega
          nlinarith
        have hreal : ((j.val + l + 2 : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa [Nat.cast_mul, sq] using hreal
      have hfrac_le :
          ((j.val + l + 1 : ℕ) : ℝ) / ((j.val + l + 2 : ℕ) : ℝ) ≤ 1 - 1 / (n : ℝ) ^ 2 := by
        have hd_pos : (0 : ℝ) < ((j.val + l + 2 : ℕ) : ℝ) := by positivity
        have hsplit : ((j.val + l + 1 : ℕ) : ℝ) / ((j.val + l + 2 : ℕ) : ℝ) =
            1 - 1 / ((j.val + l + 2 : ℕ) : ℝ) := by
          rw [one_sub_div hd_pos.ne']
          have : ((j.val + l + 2 : ℕ) : ℝ) - 1 = ((j.val + l + 1 : ℕ) : ℝ) := by
            rw [show j.val + l + 2 = (j.val + l + 1) + 1 by omega, Nat.cast_succ]
            ring
          rw [this]
        rw [hsplit]
        have hinv_le : 1 / (n : ℝ) ^ 2 ≤ 1 / ((j.val + l + 2 : ℕ) : ℝ) :=
          one_div_le_one_div_of_le hd_pos hjl_le_n2
        linarith
      linarith
    have hdenom :
        ((j.val + 2 : ℕ) : ℝ) / (((j.val + l + 2 : ℕ) : ℝ) * (1 - γ⁻¹ ^ m) ^ l) ≤
          ((j.val + 2 : ℕ) : ℝ) / ((j.val + l + 1 : ℕ) : ℝ) := by
      have hd1 : 0 < ((j.val + l + 1 : ℕ) : ℝ) := by positivity
      have hd2 : 0 < ((j.val + l + 2 : ℕ) : ℝ) := by positivity
      have hmul_le : ((j.val + l + 1 : ℕ) : ℝ) ≤
          ((j.val + l + 2 : ℕ) : ℝ) * (1 - γ⁻¹ ^ m) ^ l := by
        have h := (div_le_iff₀ hd2).mp hbern
        rwa [mul_comm] at h
      exact div_le_div_of_nonneg_left (by positivity) hd1 hmul_le
    have hγ_le_exp :
        γ ^ (j.val + l + 1) ≤ Real.exp (3 * (m : ℝ)⁻¹ * (n : ℝ) * Real.log (n : ℝ)) := by
      have hle_n : γ ^ (j.val + l + 1) ≤ γ ^ n :=
        pow_le_pow_right₀ hγ_gt1.le (by have := j.isLt; omega)
      refine hle_n.trans_eq ?_
      dsimp [γ]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    calc (iteratedMDerivRadii hm r l hln).1 j
        ≤ (((j.val + 2 : ℕ) : ℝ) / (((j.val + l + 2 : ℕ) : ℝ) * (1 - γ⁻¹ ^ m) ^ l)) *
            (r.1 ⟨j.val + l, by omega⟩ * γ ^ (j.val + l + 1)) := hub
      _ = (((j.val + 2 : ℕ) : ℝ) / (((j.val + l + 2 : ℕ) : ℝ) * (1 - γ⁻¹ ^ m) ^ l)) *
            γ ^ (j.val + l + 1) * r.1 ⟨j.val + l, by omega⟩ := by ring
      _ ≤ (((j.val + 2 : ℕ) : ℝ) / ((j.val + l + 1 : ℕ) : ℝ)) *
            Real.exp (3 * (m : ℝ)⁻¹ * (n : ℝ) * Real.log (n : ℝ)) *
            r.1 ⟨j.val + l, by omega⟩ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hdenom hγ_le_exp (pow_pos hγ_pos _).le (by positivity))
            (r.2.2 _).le

private lemma prod_range_le_prod_range {f g : ℕ → ℝ} (m : ℕ)
    (hf : ∀ k < m, 0 ≤ f k) (hfg : ∀ k < m, f k ≤ g k) :
    ∏ s ∈ Finset.range m, f s ≤ ∏ s ∈ Finset.range m, g s := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    refine mul_le_mul (ih (fun k hk ↦ hf k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hfg k (Nat.lt_succ_of_lt hk))) (hfg m (Nat.lt_succ_self m))
      (hf m (Nat.lt_succ_self m))
      (Finset.prod_nonneg fun k hk ↦ (hf k (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))).trans
        (hfg k (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))))

/-- Telescopic lower bound on $r_j^{(n, m, \ell)}$ for $0 \le \ell \le n - 1$:
$$r_j^{(n, m, \ell)} \ge r_{j + \ell} \prod_{s = 1}^{\ell} \beta(j + s - 1, \alpha^m)$$
in 1-indexed notation (`j.val + 1` in Lean). -/
theorem iteratedMDerivRadii_lower_bound {n m l : ℕ} (hm : 1 ≤ m) (hln : l + 1 ≤ n)
    (r : PosOrderedTuple n) (rLower : StrictOrderedPosTuple n)
    (hr : ∀ j : Fin n, rLower.1 j ≤ r.1 j) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hα : ∀ j : Fin (n - 1),
      rLower.1 ⟨j.val, by omega⟩ / rLower.1 ⟨j.val + 1, by omega⟩ ≤ α)
    (j₀ : Fin (n - l)) :
    (∏ s ∈ Finset.range l, lowerBoundFactor (j₀.val + s + 1) (α ^ m)) *
        rLower.1 ⟨j₀.val + l, by omega⟩ ≤
      (iteratedMDerivRadii hm r l hln).1 j₀ := by
  let β : ℕ → ℝ := fun k ↦ lowerBoundFactor (k + 1) (α ^ m)
  by_cases hzero : ∃ s ∈ Finset.range l, β (j₀.val + s) = 0
  · obtain ⟨s, hs, hβ0⟩ := hzero
    have hprod0 : ∏ s ∈ Finset.range l, β (j₀.val + s) = 0 :=
      Finset.prod_eq_zero hs hβ0
    dsimp [β] at hprod0
    rw [hprod0, zero_mul]
    exact ((iteratedMDerivRadii hm r l hln).2.2 j₀).le
  · push Not at hzero
    have hβ_pos_j0 : ∀ s ∈ Finset.range l, 0 < β (j₀.val + s) := fun s hs ↦
      lt_of_le_of_ne (lowerBoundFactor_nonneg _ _) (hzero s hs).symm
    let prodβ : ℕ → ℕ → ℝ := fun t k ↦ ∏ s ∈ Finset.range t, β (k + s)
    have hprodβ_pos : ∀ {t k : ℕ}, t ≤ l → j₀.val ≤ k → 0 < prodβ t k := by
      intro t k htl hjk
      refine Finset.prod_pos fun s hs ↦ ?_
      have hs_lt : s < l := lt_of_lt_of_le (Finset.mem_range.mp hs) htl
      exact lt_of_lt_of_le (hβ_pos_j0 s (Finset.mem_range.mpr hs_lt))
        (lowerBoundFactor_mono_left (by omega) (α ^ m))
    have hprodβ_mono : ∀ {t k₁ k₂ : ℕ}, k₁ ≤ k₂ → prodβ t k₁ ≤ prodβ t k₂ := by
      intro t k₁ k₂ hk
      dsimp [prodβ]
      exact prod_range_le_prod_range t (fun _ _ ↦ lowerBoundFactor_nonneg _ _)
        (fun s _ ↦ lowerBoundFactor_mono_left (by omega) (α ^ m))
    let steps : Finset ℕ := Finset.Icc 0 l
    have h0_mem : 0 ∈ steps := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le l⟩
    let anchorTerm : ℕ → ℝ := fun t ↦
      if ht : t ≤ l ∧ t + 1 ≤ n then prodβ t j₀.val * rLower.1 ⟨j₀.val + t, by omega⟩ else 1
    let rootZeroTerm : ℕ → ℝ := fun t ↦
      if ht : t + 1 ≤ n then (iteratedMDerivRadii hm r t ht).1 ⟨0, by omega⟩ else 1
    let ε : ℝ := min (Finset.inf' steps ⟨0, h0_mem⟩ anchorTerm)
      (Finset.inf' steps ⟨0, h0_mem⟩ rootZeroTerm)
    have hε_pos : 0 < ε := by
      refine lt_min ?_ ?_
      · rw [Finset.lt_inf'_iff ⟨0, h0_mem⟩]
        intro t ht
        have htl : t ≤ l := (Finset.mem_Icc.mp ht).2
        dsimp [anchorTerm]
        split_ifs with htn
        · exact mul_pos (hprodβ_pos htl le_rfl) (rLower.2.2 _)
        · exact zero_lt_one
      · rw [Finset.lt_inf'_iff ⟨0, h0_mem⟩]
        intro t _
        dsimp [rootZeroTerm]
        split_ifs with htn
        · exact (iteratedMDerivRadii hm r t htn).2.2 _
        · exact zero_lt_one
    have hε_le_anchor : ∀ {t : ℕ} (htl : t ≤ l) (htn : t + 1 ≤ n),
        ε ≤ prodβ t j₀.val * rLower.1 ⟨j₀.val + t, by omega⟩ := by
      intro t htl htn
      refine (min_le_left _ _).trans ?_
      have hmem : t ∈ steps := Finset.mem_Icc.mpr ⟨Nat.zero_le t, htl⟩
      have hle := Finset.inf'_le anchorTerm hmem
      dsimp [anchorTerm] at hle
      split_ifs at hle
      · exact hle
      · omega
    have hε_le_root0 : ∀ {t : ℕ} (htl : t ≤ l) (htn : t + 1 ≤ n),
        ε ≤ (iteratedMDerivRadii hm r t htn).1 ⟨0, by omega⟩ := by
      intro t htl htn
      refine (min_le_right _ _).trans ?_
      have hmem : t ∈ steps := Finset.mem_Icc.mpr ⟨Nat.zero_le t, htl⟩
      have hle := Finset.inf'_le rootZeroTerm hmem
      dsimp [rootZeroTerm] at hle
      split_ifs at hle
      exact hle
    let Lval : (t : ℕ) → t + 1 ≤ n → Fin (n - t) → ℝ := fun t htn k ↦
      if k.val < j₀.val then ε * α ^ (j₀.val - k.val)
      else prodβ t k.val * rLower.1 ⟨k.val + t, by omega⟩
    have hLval_pos : ∀ {t : ℕ} (htl : t ≤ l) (htn : t + 1 ≤ n) (k : Fin (n - t)),
        0 < Lval t htn k := fun {t} htl htn k ↦ by
      dsimp [Lval]
      split_ifs with hk
      · exact mul_pos hε_pos (pow_pos hα0 _)
      · exact mul_pos (hprodβ_pos htl (by omega)) (rLower.2.2 _)
    have hLval_ratio : ∀ {t : ℕ} (htl : t ≤ l) (htn : t + 1 ≤ n) (i : Fin ((n - t) - 1)),
        Lval t htn ⟨i.val, by omega⟩ / Lval t htn ⟨i.val + 1, by omega⟩ ≤ α := by
      intro t htl htn i
      rw [div_le_iff₀ (hLval_pos htl htn _)]
      dsimp [Lval]
      by_cases hi1 : i.val + 1 < j₀.val
      · have hi : i.val < j₀.val := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hi),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hi1)]
        have hexp : j₀.val - i.val = (j₀.val - (i.val + 1)) + 1 := by omega
        rw [hexp, pow_succ']
        ring_nf
        exact le_rfl
      · by_cases hi : i.val < j₀.val
        · have hij0 : i.val + 1 = j₀.val := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hi),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hi1 h)]
          have hexp : j₀.val - i.val = 1 := by omega
          rw [hexp, pow_one]
          simp only [hij0]
          have hanc := hε_le_anchor htl htn
          calc ε * α = α * ε := by ring
            _ ≤ α * (prodβ t j₀.val * rLower.1 ⟨j₀.val + t, by omega⟩) :=
                mul_le_mul_of_nonneg_left hanc hα0.le
        · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hi h),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hi1 h)]
          have hstep : rLower.1 ⟨i.val + t, by omega⟩ ≤ α * rLower.1 ⟨i.val + 1 + t, by omega⟩ := by
            have := (div_le_iff₀ (rLower.2.2 _)).mp (hα ⟨i.val + t, by omega⟩)
            simpa [Nat.add_assoc, Nat.add_comm 1 t] using this
          calc prodβ t i.val * rLower.1 ⟨i.val + t, by omega⟩
              ≤ prodβ t (i.val + 1) * (α * rLower.1 ⟨i.val + 1 + t, by omega⟩) :=
                mul_le_mul (hprodβ_mono (by omega)) hstep
                  (rLower.2.2 _).le (hprodβ_pos htl (by omega)).le
            _ = α * (prodβ t (i.val + 1) * rLower.1 ⟨i.val + 1 + t, by omega⟩) := by ring
    have hLval_strict : ∀ {t : ℕ} (htl : t ≤ l) (htn : t + 1 ≤ n),
        StrictMono (Lval t htn) := by
      intro t htl htn k₁ k₂ hk
      have hsucc : ∀ (d : ℕ) (hd : k₁.val + d + 1 < n - t),
          Lval t htn ⟨k₁.val, by omega⟩ < Lval t htn ⟨k₁.val + d + 1, hd⟩ := by
        intro d
        induction d with
        | zero =>
          intro hd
          have hstep := (div_le_iff₀ (hLval_pos htl htn ⟨k₁.val + 1, hd⟩)).mp
            (hLval_ratio htl htn ⟨k₁.val, by omega⟩)
          have hrhs_pos := hLval_pos htl htn ⟨k₁.val + 1, hd⟩
          have hlt : Lval t htn ⟨k₁.val, by omega⟩ < Lval t htn ⟨k₁.val + 1, hd⟩ := by nlinarith
          simpa using hlt
        | succ d ih =>
          intro hd
          have hstep := (div_le_iff₀ (hLval_pos htl htn ⟨k₁.val + d + 2, hd⟩)).mp
            (hLval_ratio htl htn ⟨k₁.val + d + 1, by omega⟩)
          have hrhs_pos := hLval_pos htl htn ⟨k₁.val + d + 2, hd⟩
          have hlt : Lval t htn ⟨k₁.val + d + 1, by omega⟩ <
              Lval t htn ⟨k₁.val + d + 2, hd⟩ := by nlinarith
          exact (ih (by omega)).trans (by simpa [Nat.add_assoc] using hlt)
      obtain ⟨d, hd⟩ : ∃ d, k₂.val = k₁.val + d + 1 := ⟨k₂.val - k₁.val - 1, by omega⟩
      rw [show k₂ = ⟨k₁.val + d + 1, by omega⟩ from Fin.ext hd]
      exact hsucc d (by omega)
    have hind : ∀ (t : ℕ) (htl : t ≤ l) (htn : t + 1 ≤ n) (k : Fin (n - t)),
        Lval t htn k ≤ (iteratedMDerivRadii hm r t htn).1 k := by
      intro t
      induction t with
      | zero =>
        intro htl htn k
        dsimp [Lval]
        split_ifs with hk
        · calc ε * α ^ (j₀.val - k.val)
              ≤ ε * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hα0.le hα1.le) hε_pos.le
            _ = ε := mul_one ε
            _ ≤ (iteratedMDerivRadii hm r 0 htn).1 ⟨0, by omega⟩ := hε_le_root0 htl htn
            _ ≤ (iteratedMDerivRadii hm r 0 htn).1 k :=
                (iteratedMDerivRadii hm r 0 htn).2.1 (Fin.mk_le_mk.mpr (Nat.zero_le _))
        · simp only [prodβ, Finset.range_zero, Finset.prod_empty, one_mul,
            iteratedMDerivRadii_zero]
          exact hr k
      | succ t ih =>
        intro htl htn k
        by_cases hk : k.val < j₀.val
        · dsimp [Lval]
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hk)]
          calc ε * α ^ (j₀.val - k.val)
              ≤ ε * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hα0.le hα1.le) hε_pos.le
            _ = ε := mul_one ε
            _ ≤ (iteratedMDerivRadii hm r (t + 1) htn).1 ⟨0, by omega⟩ := hε_le_root0 htl htn
            _ ≤ (iteratedMDerivRadii hm r (t + 1) htn).1 k :=
                (iteratedMDerivRadii hm r (t + 1) htn).2.1 (Fin.mk_le_mk.mpr (Nat.zero_le _))
        · let LTuple : StrictOrderedPosTuple (n - t) :=
            ⟨Lval t (by omega),
              ⟨hLval_strict (by omega) (by omega), hLval_pos (by omega) (by omega)⟩⟩
          rw [iteratedMDerivRadii_succ]
          have hlb := mthDerivRadialRadii_lower_bound (by omega : 2 ≤ n - t) hm
            (iteratedMDerivRadii hm r t (by omega)) LTuple
            (fun i ↦ ih (by omega) (by omega) i) hα0 hα1
            (fun i ↦ hLval_ratio (by omega) (by omega) i) k
          refine le_trans ?_ hlb
          dsimp [Lval, LTuple]
          have hklt : k.val < n - (t + 1) := k.isLt
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hk h),
            ite_eq_right_iff.mpr fun h ↦ False.elim (by omega)]
          have hprod_split : prodβ (t + 1) k.val = β k.val * prodβ t (k.val + 1) := by
            dsimp [prodβ]
            rw [Finset.prod_range_succ', mul_comm]
            simp [Nat.add_comm, Nat.add_left_comm]
          have hidx : (⟨k.val + 1 + t, by omega⟩ : Fin n) = ⟨k.val + (t + 1), by omega⟩ := by
            ext; dsimp; omega
          dsimp [β] at hprod_split
          rw [hprod_split, hidx]
          ring_nf
          exact le_rfl
    have hfinal := hind l le_rfl hln j₀
    dsimp [Lval, prodβ, β] at hfinal
    rwa [ite_eq_right_iff.mpr (fun h ↦ False.elim (lt_irrefl j₀.val h))] at hfinal

private lemma telescoping_lower_fraction {j l : ℕ} (hj : 2 ≤ j) (hl : 1 ≤ l) :
    (∏ s ∈ Finset.range l,
        (((j + s - 2 : ℕ) : ℝ) / ((j + s - 1 : ℕ) : ℝ))) =
      ((j - 2 : ℕ) : ℝ) / ((j + l - 2 : ℕ) : ℝ) := by
  induction l with
  | zero => omega
  | succ l ih =>
    rcases eq_or_ne l 0 with rfl | hl0
    · simp
    · have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
      rw [Finset.prod_range_succ, ih hl1]
      have hd_ne : ((j + l - 2 : ℕ) : ℝ) ≠ 0 := by
        have : 1 ≤ j + l - 2 := by omega
        positivity
      rw [div_mul_div_cancel₀ hd_ne]
      congr 2

/-- Exponential specialization of the lower bound on $r_j^{(n, m, \ell)}$ for $n \ge 3$ and
$j \ge 3$ in 1-indexed notation (`2 ≤ j.val` in Lean, lines 794–810 of `Dynamicsofrootsets.tex`). -/
theorem iteratedMDerivRadii_lower_bound_exp {n m l : ℕ} (hn : 3 ≤ n) (hm : 1 ≤ m)
    (hln : l + 1 ≤ n) (r : PosOrderedTuple n) (j : Fin (n - l)) (hj : 2 ≤ j.val) :
    (((j.val - 2 : ℕ) : ℝ) / ((j.val + l - 2 : ℕ) : ℝ)) *
        Real.exp (-3 * (m : ℝ)⁻¹ * (n : ℝ) * Real.log (n : ℝ)) *
        r.1 ⟨j.val + l, by omega⟩ ≤
      (iteratedMDerivRadii hm r l hln).1 j := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_gt_exp : Real.exp 1 < (n : ℝ) :=
    lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) (Nat.cast_le.mpr hn)
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos 1) hn_gt_exp
  rcases eq_or_ne l 0 with rfl | hl0
  · rw [iteratedMDerivRadii_zero]
    have hidx : (⟨j.val + 0, by omega⟩ : Fin n) = j := by ext; dsimp
    rw [hidx]
    have hexp_le1 : Real.exp (-3 * (m : ℝ)⁻¹ * (n : ℝ) * Real.log (n : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hpos : 0 ≤ 3 * (m : ℝ)⁻¹ * (n : ℝ) * Real.log (n : ℝ) := by positivity
      linarith
    have hfrac_le1 : ((j.val - 2 : ℕ) : ℝ) / ((j.val + 0 - 2 : ℕ) : ℝ) ≤ 1 := by
      have heq : j.val + 0 - 2 = j.val - 2 := by omega
      rw [heq]
      rcases eq_or_ne (j.val - 2) 0 with h0 | hne
      · simp [h0]
      · rw [div_self (Nat.cast_ne_zero.mpr hne)]
    calc (((j.val - 2 : ℕ) : ℝ) / ((j.val + 0 - 2 : ℕ) : ℝ)) *
            Real.exp (-3 * (m : ℝ)⁻¹ * (n : ℝ) * Real.log (n : ℝ)) * r.1 j
        ≤ (1 * 1) * r.1 j :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hfrac_le1 hexp_le1 (Real.exp_pos _).le zero_le_one) (r.2.2 j).le
      _ = r.1 j := by ring
  · have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr hl0
    let γ : ℝ := Real.exp (3 * (m : ℝ)⁻¹ * Real.log (n : ℝ))
    have hγ_gt1 : 1 < γ := Real.one_lt_exp_iff.mpr (by positivity)
    have hγ_pos : 0 < γ := zero_lt_one.trans hγ_gt1
    let rLower : StrictOrderedPosTuple n :=
      ⟨fun i : Fin n ↦ r.1 i * γ ^ ((i.val + 1 : ℤ) - (n : ℤ)),
        ⟨fun i₁ i₂ hi ↦ mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
            (r.2.1 hi.le) (zpow_lt_zpow_right₀ hγ_gt1 (by omega))
            (zpow_pos hγ_pos _).le (r.2.2 i₂),
         fun i ↦ mul_pos (r.2.2 i) (zpow_pos hγ_pos _)⟩⟩
    have hr_ge : ∀ i : Fin n, rLower.1 i ≤ r.1 i := fun i ↦ by
      dsimp [rLower]
      have hexp_nonpos : (i.val + 1 : ℤ) - (n : ℤ) ≤ 0 := by
        have := i.isLt; omega
      exact mul_le_of_le_one_right (r.2.2 i).le (zpow_le_one_of_nonpos₀ hγ_gt1.le hexp_nonpos)
    have hα_pos : 0 < γ⁻¹ := inv_pos.mpr hγ_pos
    have hα_lt1 : γ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ_gt1
    have hratio : ∀ i : Fin (n - 1),
        rLower.1 ⟨i.val, by omega⟩ / rLower.1 ⟨i.val + 1, by omega⟩ ≤ γ⁻¹ := fun i ↦ by
      dsimp [rLower]
      rw [div_le_iff₀ (mul_pos (r.2.2 _) (zpow_pos hγ_pos _))]
      have hexp : ((i.val + 1 : ℤ) - (n : ℤ)) =
          (-1 : ℤ) + ((i.val + 1 + 1 : ℤ) - (n : ℤ)) := by omega
      rw [hexp, zpow_add₀ hγ_pos.ne', zpow_neg_one]
      calc r.1 ⟨i.val, by omega⟩ * (γ⁻¹ * γ ^ ((i.val + 1 + 1 : ℤ) - (n : ℤ)))
          = γ⁻¹ * (r.1 ⟨i.val, by omega⟩ * γ ^ ((i.val + 1 + 1 : ℤ) - (n : ℤ))) := by ring
        _ ≤ γ⁻¹ * (r.1 ⟨i.val + 1, by omega⟩ * γ ^ ((i.val + 1 + 1 : ℤ) - (n : ℤ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (r.2.1 (Fin.mk_le_mk.mpr (by omega)))
                (zpow_pos hγ_pos _).le) hα_pos.le
    have hlb := iteratedMDerivRadii_lower_bound hm hln r rLower hr_ge hα_pos hα_lt1 hratio j
    have hlog_inv_pow : Real.log ((γ⁻¹ ^ m)⁻¹) = 3 * Real.log (n : ℝ) := by
      rw [inv_pow, inv_inv]
      dsimp [γ]
      rw [← Real.exp_nat_mul, Real.log_exp]
      field_simp [hm_pos.ne']
    have hlogNeg0 : logNeg (Real.log ((γ⁻¹ ^ m)⁻¹)) = 0 := by
      have hnonpos : -Real.log (3 * Real.log (n : ℝ)) ≤ 0 :=
        neg_nonpos.mpr (Real.log_nonneg (by linarith))
      rw [logNeg_def, hlog_inv_pow, max_eq_left hnonpos]
    have hB_le1 :
        (2 + logNeg (Real.log ((γ⁻¹ ^ m)⁻¹))) / Real.log ((γ⁻¹ ^ m)⁻¹) ≤ 1 := by
      rw [hlogNeg0, add_zero, hlog_inv_pow, div_le_one (by linarith)]
      linarith
    have hfactor_ge : ∀ s : ℕ,
        (((j.val + s - 2 : ℕ) : ℝ) / ((j.val + s - 1 : ℕ) : ℝ)) ≤
          lowerBoundFactor (j.val + s + 1) (γ⁻¹ ^ m) := fun s ↦ by
      rw [lowerBoundFactor_def]
      have hd_pos : (0 : ℝ) < ((j.val + s - 1 : ℕ) : ℝ) := by
        have : 1 ≤ j.val + s - 1 := by omega
        positivity
      have hd_le_max : ((j.val + s - 1 : ℕ) : ℝ) ≤
          max 1 (((j.val + s + 1 : ℕ) : ℝ) - 1 -
            (2 + logNeg (Real.log ((γ⁻¹ ^ m)⁻¹))) / Real.log ((γ⁻¹ ^ m)⁻¹)) := by
        refine le_max_of_le_right ?_
        have hcast : ((j.val + s - 1 : ℕ) : ℝ) = ((j.val + s + 1 : ℕ) : ℝ) - 2 := by
          rw [show j.val + s + 1 = (j.val + s - 1) + 2 by omega, Nat.cast_add, Nat.cast_ofNat]
          ring
        linarith
      have hdiv_le :
          1 / max 1 (((j.val + s + 1 : ℕ) : ℝ) - 1 -
            (2 + logNeg (Real.log ((γ⁻¹ ^ m)⁻¹))) / Real.log ((γ⁻¹ ^ m)⁻¹)) ≤
            1 / ((j.val + s - 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le hd_pos hd_le_max
      have hsub_eq :
          1 - 1 / ((j.val + s - 1 : ℕ) : ℝ) =
            ((j.val + s - 2 : ℕ) : ℝ) / ((j.val + s - 1 : ℕ) : ℝ) := by
        rw [one_sub_div hd_pos.ne']
        have hcast : ((j.val + s - 1 : ℕ) : ℝ) - 1 = ((j.val + s - 2 : ℕ) : ℝ) := by
          rw [show j.val + s - 1 = (j.val + s - 2) + 1 by omega, Nat.cast_succ]
          ring
        rw [hcast]
      linarith
    have hprod_ge :
        (((j.val - 2 : ℕ) : ℝ) / ((j.val + l - 2 : ℕ) : ℝ)) ≤
          ∏ s ∈ Finset.range l, lowerBoundFactor (j.val + s + 1) (γ⁻¹ ^ m) := by
      rw [← telescoping_lower_fraction hj hl1]
      exact prod_range_le_prod_range l (fun _ _ ↦ by positivity) (fun s _ ↦ hfactor_ge s)
    have hrLower_ge :
        Real.exp (-3 * (m : ℝ)⁻¹ * (n : ℝ) * Real.log (n : ℝ)) * r.1 ⟨j.val + l, by omega⟩ ≤
          rLower.1 ⟨j.val + l, by omega⟩ := by
      dsimp [rLower]
      have hexp_ge : Real.exp (-3 * (m : ℝ)⁻¹ * (n : ℝ) * Real.log (n : ℝ)) ≤
          γ ^ ((j.val + l + 1 : ℤ) - (n : ℤ)) := by
        have h1 : γ ^ (-(n : ℤ)) ≤ γ ^ ((j.val + l + 1 : ℤ) - (n : ℤ)) :=
          zpow_le_zpow_right₀ hγ_gt1.le (by omega)
        refine le_trans ?_ h1
        rw [zpow_neg, zpow_natCast]
        dsimp [γ]
        rw [← Real.exp_nat_mul, ← Real.exp_neg]
        ring_nf
        exact le_rfl
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hexp_ge (r.2.2 _).le
    refine le_trans ?_ hlb
    calc (((j.val - 2 : ℕ) : ℝ) / ((j.val + l - 2 : ℕ) : ℝ)) *
            Real.exp (-3 * (m : ℝ)⁻¹ * (n : ℝ) * Real.log (n : ℝ)) *
            r.1 ⟨j.val + l, by omega⟩
        = (((j.val - 2 : ℕ) : ℝ) / ((j.val + l - 2 : ℕ) : ℝ)) *
            (Real.exp (-3 * (m : ℝ)⁻¹ * (n : ℝ) * Real.log (n : ℝ)) *
              r.1 ⟨j.val + l, by omega⟩) := by ring
      _ ≤ (∏ s ∈ Finset.range l, lowerBoundFactor (j.val + s + 1) (γ⁻¹ ^ m)) *
            rLower.1 ⟨j.val + l, by omega⟩ :=
          mul_le_mul hprod_ge hrLower_ge
            (mul_nonneg (Real.exp_pos _).le (r.2.2 _).le)
            (Finset.prod_nonneg fun s _ ↦ lowerBoundFactor_nonneg _ _)

end IteratedMDeriv

/-! ### Intermediate $(\ell m - q)$-th derivative and monotonicity sandwich -/

section FractionalStep

/-- Positive radial root tuple $r^{(n, m, \ell - q/m)}$ of length $n - \ell$ associated with the
$(\ell m - q)$-th derivative of $P_{n, m}$ for $1 \le \ell \le n - 1$ and $0 \le q \le m - 1$. -/
def fractionalStepRadii {n m : ℕ} (hm : 1 ≤ m) (r : PosOrderedTuple n) (l q : ℕ)
    (hl1 : 1 ≤ l) (hln : l + 1 ≤ n) (hqm : q ≤ m - 1) : PosOrderedTuple (n - l) :=
  if hq : q = 0 then
    iteratedMDerivRadii hm r l hln
  else
    let rPrev := iteratedMDerivRadii hm r (l - 1) (by omega)
    let zMid := iteratedRadialSortedRoots (by omega : 2 ≤ n - (l - 1)) hm
      (posTuplePow rPrev m) (m - q) (by omega) (by omega)
    ⟨fun j : Fin (n - l) ↦
        (zMid.1 ⟨j.val, by omega⟩) ^ ((1 : ℝ) / (m : ℝ)),
      ⟨fun i _ hij ↦ Real.rpow_le_rpow
          (zMid.2.2 ⟨i.val, by omega⟩).le
          (zMid.2.1 (Fin.mk_le_mk.mpr hij))
          (by positivity),
       fun j ↦ Real.rpow_pos_of_pos (zMid.2.2 ⟨j.val, by omega⟩) _⟩⟩

/-- When `q = 0`, `fractionalStepRadii` agrees with `iteratedMDerivRadii hm r l hln`. -/
@[simp, grind =]
theorem fractionalStepRadii_zero {n m : ℕ} (hm : 1 ≤ m) (r : PosOrderedTuple n) (l : ℕ)
    (hl1 : 1 ≤ l) (hln : l + 1 ≤ n) (hqm : 0 ≤ m - 1) :
    fractionalStepRadii hm r l 0 hl1 hln hqm = iteratedMDerivRadii hm r l hln := by
  simp [fractionalStepRadii]

/-- Componentwise evaluation of `fractionalStepRadii` for `1 ≤ q`. -/
theorem fractionalStepRadii_apply_of_pos {n m : ℕ} (hm : 1 ≤ m) (r : PosOrderedTuple n)
    {l q : ℕ} (hl1 : 1 ≤ l) (hln : l + 1 ≤ n) (hq1 : 1 ≤ q) (hqm : q ≤ m - 1)
    (j : Fin (n - l)) :
    (fractionalStepRadii hm r l q hl1 hln hqm).1 j =
      ((iteratedRadialSortedRoots (by omega : 2 ≤ n - (l - 1)) hm
        (posTuplePow (iteratedMDerivRadii hm r (l - 1) (by omega)) m) (m - q)
        (by omega) (by omega)).1 ⟨j.val, by omega⟩) ^ ((1 : ℝ) / (m : ℝ)) := by
  simp [fractionalStepRadii, Nat.ne_of_gt hq1]

/-- Raising `(fractionalStepRadii hm r l q ...).1 j` to the `m`-th power when `1 ≤ q`. -/
theorem fractionalStepRadii_pow_m_of_pos {n m : ℕ} (hm : 1 ≤ m) (r : PosOrderedTuple n)
    {l q : ℕ} (hl1 : 1 ≤ l) (hln : l + 1 ≤ n) (hq1 : 1 ≤ q) (hqm : q ≤ m - 1)
    (j : Fin (n - l)) :
    ((fractionalStepRadii hm r l q hl1 hln hqm).1 j) ^ m =
      (iteratedRadialSortedRoots (by omega : 2 ≤ n - (l - 1)) hm
        (posTuplePow (iteratedMDerivRadii hm r (l - 1) (by omega)) m) (m - q)
        (by omega) (by omega)).1 ⟨j.val, by omega⟩ := by
  let zMid := iteratedRadialSortedRoots (by omega : 2 ≤ n - (l - 1)) hm
    (posTuplePow (iteratedMDerivRadii hm r (l - 1) (by omega)) m) (m - q)
    (by omega) (by omega)
  have hy_pos : 0 < zMid.1 ⟨j.val, by omega⟩ := zMid.2.2 _
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [fractionalStepRadii_apply_of_pos hm r hl1 hln hq1 hqm j]
  change ((zMid.1 ⟨j.val, by omega⟩) ^ ((1 : ℝ) / (m : ℝ))) ^ m = zMid.1 ⟨j.val, by omega⟩
  rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hy_pos.le, one_div_mul_cancel hm_ne, Real.rpow_one]

/-- Exact factorization of the $(\ell m - q)$-th derivative of $P_{n, m}$ for
$1 \le \ell \le n - 1$ and $0 \le q \le m - 1$ (lines 814–818 of `Dynamicsofrootsets.tex`):
$$P_{n, m}^{(\ell m - q)}(z) = \frac{(nm)!}{((n-\ell)m + q)!} z^q
\prod_{j=1}^{n-\ell} (z^m - (r_j^{(n, m, \ell - q/m)})^m).$$ -/
theorem derivative_sub_radialPoly_eq {n m : ℕ} (hm : 1 ≤ m) (r : PosOrderedTuple n)
    {l q : ℕ} (hl1 : 1 ≤ l) (hln : l + 1 ≤ n) (hqm : q ≤ m - 1) :
    (derivative^[l * m - q]) (radialPoly n m r.1) =
      C ((Nat.descFactorial (n * m) (l * m - q) : ℕ) : ℂ) * X ^ q *
        radialPoly (n - l) m (fractionalStepRadii hm r l q hl1 hln hqm).1 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [Nat.sub_zero, pow_zero, mul_one, fractionalStepRadii_zero,
      derivative_mul_m_radialPoly_eq hm r hln]
    have hm_le : l * m ≤ n * m := Nat.mul_le_mul_right m (by omega)
    have hsub : n * m - l * m = (n - l) * m := (Nat.sub_mul n l m).symm
    rw [Nat.descFactorial_eq_div hm_le, hsub]
  · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
    let k : ℕ := m - q
    have hk1 : 1 ≤ k := by omega
    have hkm : k ≤ m := by omega
    have hmk : m - k = q := by omega
    have hsteps : l * m - q = k + (l - 1) * m := by
      have hl_eq : l = (l - 1) + 1 := by omega
      conv_lhs => rw [hl_eq, Nat.add_mul, one_mul]
      omega
    let rPrev := iteratedMDerivRadii hm r (l - 1) (by omega)
    let Q₀ : ℝ[X] := ∏ j : Fin (n - (l - 1)), (X - C ((posTuplePow rPrev m).1 j))
    have hP_prev :
        radialPoly (n - (l - 1)) m rPrev.1 = (Q₀.map (algebraMap ℝ ℂ)).comp (X ^ m) := by
      rw [radialPoly_eq_map_comp_X_pow]
      congr 2
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp
    let c₁ : ℝ := ((Nat.factorial (n * m) / Nat.factorial ((n - (l - 1)) * m) : ℕ) : ℝ)
    let c₂ : ℝ := (iteratedRadialPoly m Q₀ k).leadingCoeff
    let s := fractionalStepRadii hm r l q hl1 hln hqm
    have hQk_fac :
        iteratedRadialPoly m Q₀ k =
          C c₂ * ∏ i : Fin (n - l), (X - C (s.1 i ^ m)) := by
      have hfac := eq_prod_sortedRootsAsc_of_splits
        (splits_iteratedRadialPoly_prod (by omega : 2 ≤ n - (l - 1)) hm
          (posTuplePow rPrev m) hk1 hkm)
        (n - (l - 1) - 1)
        (card_roots_iteratedRadialPoly_prod (by omega : 2 ≤ n - (l - 1)) hm
          (posTuplePow rPrev m) hk1 hkm)
      rw [sortedRootsAsc_iteratedRadialPoly_prod (by omega : 2 ≤ n - (l - 1)) hm
        (posTuplePow rPrev m) hk1 hkm] at hfac
      have hprod_eq :
          (∏ i : Fin (n - (l - 1) - 1),
            (X - C ((iteratedRadialSortedRoots (by omega : 2 ≤ n - (l - 1)) hm
              (posTuplePow rPrev m) k hk1 hkm).1 i))) =
          ∏ i : Fin (n - l), (X - C (s.1 i ^ m)) := by
        refine Finset.prod_bij
          (fun (i : Fin (n - (l - 1) - 1)) _ ↦ (⟨i.val, by omega⟩ : Fin (n - l)))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun i _ ↦ ?_)
        congr 2
        have hpow := fractionalStepRadii_pow_m_of_pos hm r hl1 hln hq1 hqm ⟨i.val, by omega⟩
        dsimp [s, k, rPrev]
        rw [hpow]
      rw [hprod_eq] at hfac
      exact hfac
    have hderiv_form :
        (derivative^[l * m - q]) (radialPoly n m r.1) =
          C ((c₁ * c₂ : ℝ) : ℂ) * X ^ q * radialPoly (n - l) m s.1 := by
      rw [hsteps, Function.iterate_add_apply,
        derivative_mul_m_radialPoly_eq hm r (by omega : (l - 1) + 1 ≤ n),
        iterate_derivative_C_mul]
      change C (c₁ : ℂ) * (derivative^[k]) (radialPoly (n - (l - 1)) m rPrev.1) = _
      rw [hP_prev, iterated_derivative_map_comp_X_pow hm hk1 hkm Q₀, hmk, hQk_fac]
      simp only [Polynomial.map_mul, Polynomial.map_C, mul_comp, C_comp]
      rw [← radialPoly_eq_map_comp_X_pow]
      have hcc : C (c₁ : ℂ) * C ((algebraMap ℝ ℂ) c₂) = C ((c₁ * c₂ : ℝ) : ℂ) := by
        simp [map_mul]
      rw [← mul_assoc, ← mul_assoc, mul_right_comm (C (c₁ : ℂ)) (X ^ q) (C ((algebraMap ℝ ℂ) c₂)),
        hcc]
    let d : ℕ := l * m - q
    let rem : ℕ := (n - l) * m + q
    have hrem_add : rem + d = n * m := by
      dsimp [rem, d]
      have hl_le : l ≤ n := by omega
      have hmul_sub : (n - l) * m = n * m - l * m := Nat.sub_mul n l m
      have hlm_le : l * m ≤ n * m := Nat.mul_le_mul_right m hl_le
      have hq_le : q ≤ l * m := by
        calc q ≤ m := by omega
          _ = 1 * m := (one_mul m).symm
          _ ≤ l * m := Nat.mul_le_mul_right m hl1
      omega
    have hcoeff_lhs : ((derivative^[d]) (radialPoly n m r.1)).coeff rem =
        ((Nat.descFactorial (n * m) d : ℕ) : ℂ) := by
      rw [coeff_iterate_derivative, hrem_add,
        ← natDegree_radialPoly n (by omega : 0 < m) r.1,
        (monic_radialPoly n (by omega : 0 < m) r.1).coeff_natDegree,
        nsmul_eq_mul, mul_one, natDegree_radialPoly n (by omega : 0 < m) r.1]
    have hcoeff_rhs :
        (C ((c₁ * c₂ : ℝ) : ℂ) * X ^ q * radialPoly (n - l) m s.1).coeff rem =
          ((c₁ * c₂ : ℝ) : ℂ) := by
      rw [mul_assoc, coeff_C_mul]
      have hrem_eq : rem = (n - l) * m + q := rfl
      rw [hrem_eq, coeff_X_pow_mul,
        ← natDegree_radialPoly (n - l) (by omega : 0 < m) s.1,
        (monic_radialPoly (n - l) (by omega : 0 < m) s.1).coeff_natDegree, mul_one]
    have hc_eq : ((c₁ * c₂ : ℝ) : ℂ) = ((Nat.descFactorial (n * m) d : ℕ) : ℂ) := by
      rw [← hcoeff_rhs, ← hderiv_form, hcoeff_lhs]
    rw [hderiv_form, hc_eq]

private lemma iteratedRadialSortedRoots_antitone_step {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (w : PosOrderedTuple n) {k₁ k₂ : ℕ} (hk1 : 1 ≤ k₁) (hk12 : k₁ ≤ k₂) (hk2m : k₂ ≤ m)
    (s : Fin (n - 1)) :
    (iteratedRadialSortedRoots hn hm w k₂ (by omega) hk2m).1 s ≤
      (iteratedRadialSortedRoots hn hm w k₁ hk1 (by omega)).1 s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk12
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep_pos : 1 ≤ k₁ + d := by omega
    have hstep_le : k₁ + d + 1 ≤ m := by omega
    have heq : k₁ + (d + 1) = (k₁ + d) + 1 := Nat.add_assoc k₁ d 1
    simp_rw [heq]
    rw [iteratedRadialSortedRoots_succ hn hm w hstep_pos hstep_le]
    exact (radialStepSortedRoots_le hm (by omega) _ s).trans (ih (by omega) (by omega))

private lemma iteratedRadialSortedRoots_le_next {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (w : PosOrderedTuple n) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (s : Fin (n - 1)) :
    (iteratedRadialSortedRoots hn hm w k hk1 hkm).1 s ≤ w.1 ⟨s.val + 1, by omega⟩ := by
  refine (iteratedRadialSortedRoots_antitone_step hn hm w le_rfl hk1 hkm s).trans ?_
  rw [iteratedRadialSortedRoots_one]
  exact (radialZeroStepSortedRoots_mem_Icc hn w s).2

/-- Monotonicity sandwich
$r_j^{(n, m, \ell)} \le r_j^{(n, m, \ell - q/m)} \le r_{j + 1}^{(n, m, \ell - 1)}$
for $1 \le \ell \le n - 1$ and $0 \le q \le m - 1$ (lines 819–822 of `Dynamicsofrootsets.tex`). -/
theorem fractionalStepRadii_le_and_ge {n m : ℕ} (hm : 1 ≤ m) (r : PosOrderedTuple n)
    {l q : ℕ} (hl1 : 1 ≤ l) (hln : l + 1 ≤ n) (hqm : q ≤ m - 1) (j : Fin (n - l)) :
    (iteratedMDerivRadii hm r l hln).1 j ≤
        (fractionalStepRadii hm r l q hl1 hln hqm).1 j ∧
      (fractionalStepRadii hm r l q hl1 hln hqm).1 j ≤
        (iteratedMDerivRadii hm r (l - 1) (by omega)).1 ⟨j.val + 1, by omega⟩ := by
  let rPrev := iteratedMDerivRadii hm r (l - 1) (by omega)
  let rCurr := iteratedMDerivRadii hm r l hln
  have hrCurr_eq : ∀ i : Fin (n - l),
      rCurr.1 i =
        (mthDerivRadialRadii (by omega : 2 ≤ n - (l - 1)) hm rPrev).1 ⟨i.val, by omega⟩ := by
    intro i
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    rfl
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [fractionalStepRadii_zero]
    refine ⟨le_rfl, ?_⟩
    have hpow_le : (rCurr.1 j) ^ m ≤ (rPrev.1 ⟨j.val + 1, by omega⟩) ^ m := by
      rw [hrCurr_eq j, mthDerivRadialRadii_pow_m]
      have hstep := iteratedRadialSortedRoots_le_next (by omega : 2 ≤ n - (l - 1)) hm
        (posTuplePow rPrev m) hm le_rfl ⟨j.val, by omega⟩
      simpa only [posTuplePow_apply] using hstep
    exact le_of_pow_le_pow_left₀ (by omega : m ≠ 0) (rPrev.2.2 _).le hpow_le
  · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
    let j' : Fin (n - (l - 1) - 1) := ⟨j.val, by omega⟩
    refine ⟨?_, ?_⟩
    · have hpow_le :
          (rCurr.1 j) ^ m ≤ ((fractionalStepRadii hm r l q hl1 hln hqm).1 j) ^ m := by
        rw [hrCurr_eq j, mthDerivRadialRadii_pow_m,
          fractionalStepRadii_pow_m_of_pos hm r hl1 hln hq1 hqm j]
        exact iteratedRadialSortedRoots_antitone_step (by omega : 2 ≤ n - (l - 1)) hm
          (posTuplePow rPrev m) (by omega : 1 ≤ m - q) (by omega : m - q ≤ m) le_rfl j'
      exact le_of_pow_le_pow_left₀ (by omega : m ≠ 0)
        ((fractionalStepRadii hm r l q hl1 hln hqm).2.2 j).le hpow_le
    · have hpow_le :
          ((fractionalStepRadii hm r l q hl1 hln hqm).1 j) ^ m ≤
            (rPrev.1 ⟨j.val + 1, by omega⟩) ^ m := by
        rw [fractionalStepRadii_pow_m_of_pos hm r hl1 hln hq1 hqm j]
        have hstep := iteratedRadialSortedRoots_le_next (by omega : 2 ≤ n - (l - 1)) hm
          (posTuplePow rPrev m) (by omega : 1 ≤ m - q) (by omega : m - q ≤ m) j'
        simpa only [posTuplePow_apply, j'] using hstep
      exact le_of_pow_le_pow_left₀ (by omega : m ≠ 0) (rPrev.2.2 _).le hpow_le

/-- Exponential upper and lower bounds on $r_j^{(n, m, \ell - q/m)}$ for $n \ge 3$, $j \ge 3$ in
1-indexed notation (`2 ≤ j.val` in Lean), and $0 \le q \le m - 1$
(lines 823–826 of `Dynamicsofrootsets.tex`). -/
theorem fractionalStepRadii_bounds_exp {n m l q : ℕ} (hn : 3 ≤ n) (hm : 1 ≤ m)
    (hl1 : 1 ≤ l) (hln : l + 1 ≤ n) (hqm : q ≤ m - 1)
    (r : PosOrderedTuple n) (j : Fin (n - l)) (hj : 2 ≤ j.val) :
    (((j.val - 2 : ℕ) : ℝ) / ((j.val + l - 2 : ℕ) : ℝ)) *
        Real.exp (-3 * (m : ℝ)⁻¹ * (n : ℝ) * Real.log (n : ℝ)) *
        r.1 ⟨j.val + l, by omega⟩ ≤
      (fractionalStepRadii hm r l q hl1 hln hqm).1 j ∧
    (fractionalStepRadii hm r l q hl1 hln hqm).1 j ≤
      (((j.val + 3 : ℕ) : ℝ) / ((j.val + l + 1 : ℕ) : ℝ)) *
        Real.exp (3 * (m : ℝ)⁻¹ * (n : ℝ) * Real.log (n : ℝ)) *
        r.1 ⟨j.val + l, by omega⟩ := by
  obtain ⟨hge, hle⟩ := fractionalStepRadii_le_and_ge hm r hl1 hln hqm j
  refine ⟨(iteratedMDerivRadii_lower_bound_exp hn hm hln r j hj).trans hge, ?_⟩
  refine hle.trans ?_
  have hub := iteratedMDerivRadii_upper_bound_exp (by omega : 2 ≤ n) hm (by omega : (l - 1) + 1 ≤ n)
    r ⟨j.val + 1, by omega⟩
  have heq1 : ((j.val + 1 + 2 : ℕ) : ℝ) = ((j.val + 3 : ℕ) : ℝ) := by congr 1
  have heq2 : ((j.val + 1 + (l - 1) + 1 : ℕ) : ℝ) = ((j.val + l + 1 : ℕ) : ℝ) := by
    congr 1; omega
  have hidx : (⟨j.val + 1 + (l - 1), by omega⟩ : Fin n) = ⟨j.val + l, by omega⟩ := by
    ext; dsimp; omega
  rwa [heq1, heq2, hidx] at hub

end FractionalStep

/-! ### Lemma `\label{46}`: asymptotic root structure of $P_{n, m_n}^{(\lfloor n m_n t \rfloor)}$ -/

section AsymptoticDerivativeRoots

private def epsTerm (m : ℕ → ℕ) (k : ℕ) : ℝ :=
  3 * ((m k : ℝ))⁻¹ * (k : ℝ) * Real.log (k : ℝ)

private def tailSupEps (m : ℕ → ℕ) (j : ℕ) : ℝ :=
  sSup (Set.range (fun p : ℕ ↦ epsTerm m (p + j)))

/-- Decreasing sequence $(\eta_j)_{j \ge 4}$ depending only on $(m_n)_{n \ge 1}$:
$$\eta_j = \log\frac{j - 1}{j - 3} + \log\frac{j + 2}{j - 1} +
\sup_{p \ge j} 3 m_p^{-1} p \log p$$
(lines 844–847 of `Dynamicsofrootsets.tex`). -/
def etaSeq (m : ℕ → ℕ) (j : ℕ) : ℝ :=
  Real.log (((j - 1 : ℕ) : ℝ) / ((j - 3 : ℕ) : ℝ)) +
    Real.log (((j + 2 : ℕ) : ℝ) / ((j - 1 : ℕ) : ℝ)) +
    sSup (Set.range (fun p : ℕ ↦
      3 * ((m (p + j) : ℝ))⁻¹ * ((p + j : ℕ) : ℝ) * Real.log ((p + j : ℕ) : ℝ)))

/-- Definitional unfolding of `etaSeq`. -/
theorem etaSeq_def (m : ℕ → ℕ) (j : ℕ) :
    etaSeq m j =
      Real.log (((j - 1 : ℕ) : ℝ) / ((j - 3 : ℕ) : ℝ)) +
        Real.log (((j + 2 : ℕ) : ℝ) / ((j - 1 : ℕ) : ℝ)) +
        sSup (Set.range (fun p : ℕ ↦
          3 * ((m (p + j) : ℝ))⁻¹ * ((p + j : ℕ) : ℝ) * Real.log ((p + j : ℕ) : ℝ))) := (rfl)

private lemma tendsto_epsTerm_zero {m : ℕ → ℕ} (hm_pos : ∀ n, 1 ≤ m n)
    (hm_growth :
      Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) atTop atTop) :
    Tendsto (epsTerm m) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((m n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hm_growth
  have hmul :
      Tendsto (fun n : ℕ ↦ 3 * ((m n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))⁻¹) atTop (𝓝 0) := by
    simpa using hinv.const_mul 3
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hmn1 : 1 ≤ m n := hm_pos n
  have hm_ne : (m n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos hn_gt1).ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp [epsTerm]
  field_simp [hm_ne, hn_ne, hlog_ne]

private lemma bddAbove_range_epsTerm {m : ℕ → ℕ} (hm_pos : ∀ n, 1 ≤ m n)
    (hm_growth :
      Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) atTop atTop) (j : ℕ) :
    BddAbove (Set.range (fun p : ℕ ↦ epsTerm m (p + j))) := by
  have ht := tendsto_epsTerm_zero hm_pos hm_growth
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht 1 zero_lt_one
  let M : ℝ := (Finset.range (N + j + 1)).sup'
    ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun k ↦ epsTerm m k)
  refine ⟨max 1 M, ?_⟩
  rintro _ ⟨p, rfl⟩
  by_cases hp : p + j < N + j + 1
  · refine le_max_of_le_right ?_
    exact Finset.le_sup' (fun k ↦ epsTerm m k) (Finset.mem_range.mpr hp)
  · refine le_max_of_le_left ?_
    have hdist := hN (p + j) (by omega)
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans hdist.le

private lemma tailSupEps_nonneg {m : ℕ → ℕ} (hm_pos : ∀ n, 1 ≤ m n)
    (hm_growth :
      Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) atTop atTop)
    {j : ℕ} (hj : 1 ≤ j) :
    0 ≤ tailSupEps m j := by
  have h0 : 0 ≤ epsTerm m (0 + j) := by
    dsimp [epsTerm]
    have hlog : 0 ≤ Real.log ((0 + j : ℕ) : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
    positivity
  exact h0.trans (le_csSup (bddAbove_range_epsTerm hm_pos hm_growth j) ⟨0, rfl⟩)

private lemma antitone_tailSupEps {m : ℕ → ℕ} (hm_pos : ∀ n, 1 ≤ m n)
    (hm_growth :
      Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) atTop atTop) :
    Antitone (tailSupEps m) := by
  intro j₁ j₂ hj
  refine csSup_le_csSup (bddAbove_range_epsTerm hm_pos hm_growth j₁) (Set.range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩
  have hidx : p + (j₂ - j₁) + j₁ = p + j₂ := by omega
  refine ⟨p + (j₂ - j₁), ?_⟩
  dsimp only
  rw [hidx]

private lemma tendsto_tailSupEps_zero {m : ℕ → ℕ} (hm_pos : ∀ n, 1 ≤ m n)
    (hm_growth :
      Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) atTop atTop) :
    Tendsto (tailSupEps m) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_epsTerm_zero hm_pos hm_growth) (ε / 2)
    (half_pos hε)
  refine ⟨max 1 N, fun j hj ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tailSupEps_nonneg hm_pos hm_growth (by omega))]
  have hle : tailSupEps m j ≤ ε / 2 := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    have hdist := hN (p + j) (by omega)
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans hdist.le
  linarith

/-- The sequence `etaSeq m` is antitone on `{j | 4 ≤ j}`. -/
theorem antitoneOn_etaSeq {m : ℕ → ℕ} (hm_pos : ∀ n, 1 ≤ m n)
    (hm_growth :
      Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) atTop atTop) :
    AntitoneOn (etaSeq m) (Set.Ici 4) := by
  intro j₁ hj₁ j₂ hj₂ hj12
  have hj₁4 : 4 ≤ j₁ := hj₁
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hj₁4
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hj12
  have h1 : 1 ≤ 4 + a - 3 := by omega
  have h2 : 1 ≤ 4 + a + b - 3 := by omega
  have h3 : 1 ≤ 4 + a - 1 := by omega
  have h4 : 1 ≤ 4 + a + b - 1 := by omega
  rw [etaSeq_def, etaSeq_def]
  have hlog1 :
      Real.log (((4 + a + b - 1 : ℕ) : ℝ) / ((4 + a + b - 3 : ℕ) : ℝ)) ≤
        Real.log (((4 + a - 1 : ℕ) : ℝ) / ((4 + a - 3 : ℕ) : ℝ)) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnat : (4 + a + b - 1) * (4 + a - 3) ≤ (4 + a - 1) * (4 + a + b - 3) := by
      have ha1 : 4 + a - 1 = a + 3 := by omega
      have ha3 : 4 + a - 3 = a + 1 := by omega
      have hab1 : 4 + a + b - 1 = a + b + 3 := by omega
      have hab3 : 4 + a + b - 3 = a + b + 1 := by omega
      rw [ha1, ha3, hab1, hab3]
      nlinarith
    exact_mod_cast hnat
  have hlog2 :
      Real.log (((4 + a + b + 2 : ℕ) : ℝ) / ((4 + a + b - 1 : ℕ) : ℝ)) ≤
        Real.log (((4 + a + 2 : ℕ) : ℝ) / ((4 + a - 1 : ℕ) : ℝ)) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnat : (4 + a + b + 2) * (4 + a - 1) ≤ (4 + a + 2) * (4 + a + b - 1) := by
      have ha1 : 4 + a - 1 = a + 3 := by omega
      have hab1 : 4 + a + b - 1 = a + b + 3 := by omega
      rw [ha1, hab1]
      nlinarith
    exact_mod_cast hnat
  have hsup : tailSupEps m (4 + a + b) ≤ tailSupEps m (4 + a) :=
    antitone_tailSupEps hm_pos hm_growth (by omega)
  dsimp [tailSupEps, epsTerm] at hsup
  linarith

/-- The sequence `etaSeq m` converges to `0` as `j → ∞`. -/
theorem tendsto_etaSeq_zero {m : ℕ → ℕ} (hm_pos : ∀ n, 1 ≤ m n)
    (hm_growth :
      Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) atTop atTop) :
    Tendsto (etaSeq m) atTop (𝓝 0) := by
  have hlim1 :
      Tendsto (fun j : ℕ ↦ Real.log (((j - 1 : ℕ) : ℝ) / ((j - 3 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hq : Tendsto (fun j : ℕ ↦ ((j - 1 : ℕ) : ℝ) / ((j - 3 : ℕ) : ℝ)) atTop (𝓝 1) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨Nat.ceil (2 / ε) + 5, fun j hj ↦ ?_⟩
      have hd_pos : (0 : ℝ) < ((j - 3 : ℕ) : ℝ) := by
        have : 1 ≤ j - 3 := by omega
        positivity
      have hdiff :
          ((j - 1 : ℕ) : ℝ) / ((j - 3 : ℕ) : ℝ) - 1 = 2 / ((j - 3 : ℕ) : ℝ) := by
        rw [div_sub_one hd_pos.ne']
        have hnum : ((j - 1 : ℕ) : ℝ) - ((j - 3 : ℕ) : ℝ) = 2 := by
          rw [show j - 1 = (j - 3) + 2 by omega, Nat.cast_add, Nat.cast_ofNat]
          ring
        rw [hnum]
      rw [Real.dist_eq, hdiff, abs_of_pos (by positivity)]
      rw [div_lt_iff₀' hd_pos]
      have hceil : 2 / ε < ((j - 3 : ℕ) : ℝ) :=
        Nat.lt_of_ceil_lt (by omega : Nat.ceil (2 / ε) < j - 3)
      exact (div_lt_iff₀ hε).mp hceil
    have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
    rw [Real.log_one] at hcomp
    exact hcomp
  have hlim2 :
      Tendsto (fun j : ℕ ↦ Real.log (((j + 2 : ℕ) : ℝ) / ((j - 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hq : Tendsto (fun j : ℕ ↦ ((j + 2 : ℕ) : ℝ) / ((j - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨Nat.ceil (3 / ε) + 3, fun j hj ↦ ?_⟩
      have hd_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by
        have : 1 ≤ j - 1 := by omega
        positivity
      have hdiff :
          ((j + 2 : ℕ) : ℝ) / ((j - 1 : ℕ) : ℝ) - 1 = 3 / ((j - 1 : ℕ) : ℝ) := by
        rw [div_sub_one hd_pos.ne']
        have hnum : ((j + 2 : ℕ) : ℝ) - ((j - 1 : ℕ) : ℝ) = 3 := by
          rw [show j + 2 = (j - 1) + 3 by omega, Nat.cast_add, Nat.cast_ofNat]
          ring
        rw [hnum]
      rw [Real.dist_eq, hdiff, abs_of_pos (by positivity)]
      rw [div_lt_iff₀' hd_pos]
      have hceil : 3 / ε < ((j - 1 : ℕ) : ℝ) :=
        Nat.lt_of_ceil_lt (by omega : Nat.ceil (3 / ε) < j - 1)
      exact (div_lt_iff₀ hε).mp hceil
    have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
    rw [Real.log_one] at hcomp
    exact hcomp
  have hlim3 : Tendsto (tailSupEps m) atTop (𝓝 0) := tendsto_tailSupEps_zero hm_pos hm_growth
  have hsum :
      Tendsto (fun j : ℕ ↦
        Real.log (((j - 1 : ℕ) : ℝ) / ((j - 3 : ℕ) : ℝ)) +
          Real.log (((j + 2 : ℕ) : ℝ) / ((j - 1 : ℕ) : ℝ)) +
          tailSupEps m j) atTop (𝓝 (0 + 0 + 0)) :=
    (hlim1.add hlim2).add hlim3
  rw [zero_add, zero_add] at hsum
  have heq : etaSeq m = fun j : ℕ ↦
      Real.log (((j - 1 : ℕ) : ℝ) / ((j - 3 : ℕ) : ℝ)) +
        Real.log (((j + 2 : ℕ) : ℝ) / ((j - 1 : ℕ) : ℝ)) +
        tailSupEps m j := by
    funext j
    rw [etaSeq_def]
    rfl
  rwa [heq]

/-- Lemma `\label{46}`: for fixed $t \in (0, 1)$ and $n$ sufficiently large,
$\lfloor n m_n t \rfloor = \ell m_n - q$ with $1 \le \ell \le n - 1$, $nt - 1 \le \ell \le nt + 1$,
and $0 \le q \le m_n - 1$, the roots of $P_{n, m_n}^{(\lfloor n m_n t \rfloor)}$ are $0$ with
multiplicity $q$ and $s_j e^{2\pi i k / m_n}$ for $1 \le j \le n - \ell$ and
$0 \le k \le m_n - 1$, and for $4 \le j \le n - \ell$ (1-indexed),
$$e^{-\eta_j} \frac{j - 1}{j - 1 + nt} r_{j + \ell}^{(n)} \le s_j \le
e^{\eta_j} \frac{j - 1}{j - 1 + nt} r_{j + \ell}^{(n)}.$$ -/
theorem exists_asymptotic_derivative_roots {m : ℕ → ℕ} (hm_pos : ∀ n, 1 ≤ m n)
    (hm_growth :
      Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) atTop atTop)
    (r : ∀ n, PosOrderedTuple n) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (l q : ℕ) (hl1 : 1 ≤ l) (hln : l + 1 ≤ n) (hqm : q ≤ m n - 1),
        (n : ℝ) * t - 1 ≤ (l : ℝ) ∧
        (l : ℝ) ≤ (n : ℝ) * t + 1 ∧
        Nat.floor ((n : ℝ) * (m n : ℝ) * t) = l * m n - q ∧
        let s := fractionalStepRadii (hm_pos n) (r n) l q hl1 hln hqm
        ((derivative^[Nat.floor ((n : ℝ) * (m n : ℝ) * t)])
          (radialPoly n (m n) (r n).1)).roots =
          Multiset.replicate q 0 +
            (Finset.univ : Finset (Fin (n - l) × Fin (m n))).val.map (fun p ↦
              (s.1 p.1 : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ) / (m n : ℂ))) ∧
        ∀ (j : Fin (n - l)), 3 ≤ j.val →
          Real.exp (-(etaSeq m (j.val + 1))) *
              ((j.val : ℝ) / ((j.val : ℝ) + (n : ℝ) * t)) *
              (r n).1 ⟨j.val + l, by omega⟩ ≤ s.1 j ∧
            s.1 j ≤ Real.exp (etaSeq m (j.val + 1)) *
              ((j.val : ℝ) / ((j.val : ℝ) + (n : ℝ) * t)) *
              (r n).1 ⟨j.val + l, by omega⟩ := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  let N₀ : ℕ := max 3 (max (Nat.ceil (2 / t) + 1) (Nat.ceil (2 / (1 - t)) + 1))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
  have hmn1 : 1 ≤ m n := hm_pos n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmn_pos : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnt_gt2 : 2 < (n : ℝ) * t := by
    have hceil : 2 / t < (n : ℝ) := by
      refine lt_of_le_of_lt (Nat.le_ceil (2 / t)) ?_
      exact_mod_cast (show Nat.ceil (2 / t) < n by
        have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn; omega)
    exact (div_lt_iff₀ ht0).mp hceil
  have hn1t_gt2 : 2 < (n : ℝ) * (1 - t) := by
    have hceil : 2 / (1 - t) < (n : ℝ) := by
      refine lt_of_le_of_lt (Nat.le_ceil (2 / (1 - t))) ?_
      exact_mod_cast (show Nat.ceil (2 / (1 - t)) < n by
        have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn; omega)
    exact (div_lt_iff₀ h1t).mp hceil
  let K : ℕ := Nat.floor ((n : ℝ) * (m n : ℝ) * t)
  have hK_nonneg : 0 ≤ (n : ℝ) * (m n : ℝ) * t := by positivity
  have hK_le : (K : ℝ) ≤ (n : ℝ) * (m n : ℝ) * t := Nat.floor_le hK_nonneg
  have hK_gt : (n : ℝ) * (m n : ℝ) * t < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  let l : ℕ := (K + m n - 1) / m n
  let q : ℕ := l * m n - K
  have hK_le_lm : K ≤ l * m n := by
    have hdiv := Nat.div_add_mod (K + m n - 1) (m n)
    rw [mul_comm (m n)] at hdiv
    have hmod : (K + m n - 1) % m n ≤ m n - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ hmn1)
    dsimp [l]
    omega
  have hlm_le_K : l * m n ≤ K + m n - 1 := Nat.div_mul_le_self _ _
  have hqm : q ≤ m n - 1 := by dsimp [q]; omega
  have hK_eq : K = l * m n - q := by dsimp [q]; omega
  have hl_lower : (n : ℝ) * t - 1 ≤ (l : ℝ) := by
    have h1 : (K : ℝ) ≤ (l : ℝ) * (m n : ℝ) := by exact_mod_cast hK_le_lm
    have h2 : (n : ℝ) * (m n : ℝ) * t - (m n : ℝ) ≤ (l : ℝ) * (m n : ℝ) := by
      have : (1 : ℝ) ≤ (m n : ℝ) := Nat.one_le_cast.mpr hmn1
      linarith
    have h3 : ((n : ℝ) * t - 1) * (m n : ℝ) ≤ (l : ℝ) * (m n : ℝ) := by linarith
    exact le_of_mul_le_mul_right h3 hmn_pos
  have hl_upper : (l : ℝ) ≤ (n : ℝ) * t + 1 := by
    have h1 : (l : ℝ) * (m n : ℝ) ≤ ((K + m n - 1 : ℕ) : ℝ) := by exact_mod_cast hlm_le_K
    have h2 : ((K + m n - 1 : ℕ) : ℝ) ≤ (K : ℝ) + (m n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have h3 : (l : ℝ) * (m n : ℝ) ≤ ((n : ℝ) * t + 1) * (m n : ℝ) := by linarith
    exact le_of_mul_le_mul_right h3 hmn_pos
  have hl1 : 1 ≤ l := by
    have : (1 : ℝ) < (l : ℝ) := by linarith
    exact_mod_cast this.le
  have hln : l + 1 ≤ n := by
    have hlt_n1 : (l : ℝ) < (n : ℝ) - 1 := by linarith
    have hlt_nat : (l : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; exact hlt_n1
    have : l < n - 1 := by exact_mod_cast hlt_nat
    omega
  refine ⟨l, q, hl1, hln, hqm, hl_lower, hl_upper, hK_eq, ?_, ?_⟩
  · have hfloor_eq : Nat.floor ((n : ℝ) * (m n : ℝ) * t) = l * m n - q := hK_eq
    rw [hfloor_eq, derivative_sub_radialPoly_eq hmn1 (r n) hl1 hln hqm]
    set s := fractionalStepRadii hmn1 (r n) l q hl1 hln hqm
    have hc_pos : 0 < Nat.descFactorial (n * m n) (l * m n - q) := by
      rw [Nat.descFactorial_pos]
      have : l ≤ n := by omega
      calc l * m n - q ≤ l * m n := Nat.sub_le _ _
        _ ≤ n * m n := Nat.mul_le_mul_right (m n) this
    have hc_ne : ((Nat.descFactorial (n * m n) (l * m n - q) : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hc_pos.ne'
    have hXq_ne : (X ^ q : ℂ[X]) ≠ 0 := pow_ne_zero q X_ne_zero
    have hR_ne : radialPoly (n - l) (m n) s.1 ≠ 0 :=
      (monic_radialPoly (n - l) (by omega : 0 < m n) s.1).ne_zero
    rw [mul_assoc, roots_C_mul _ hc_ne, roots_mul (mul_ne_zero hXq_ne hR_ne),
      roots_X_pow, Multiset.nsmul_singleton,
      roots_radialPoly (n - l) (by omega : 0 < m n) s.1]
  · intro j hj3
    obtain ⟨hlow_exp, hupp_exp⟩ :=
      fractionalStepRadii_bounds_exp hn3 hmn1 hl1 hln hqm (r n) j (by omega)
    let k : ℕ := j.val
    let εn : ℝ := epsTerm m n
    have hεn_eq : -εn = -3 * ((m n : ℝ))⁻¹ * (n : ℝ) * Real.log (n : ℝ) := by
      dsimp [εn, epsTerm]
      ring
    have hjlt : k < n - l := j.isLt
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnt_pos : (0 : ℝ) < (n : ℝ) * t := mul_pos hn_pos ht0
    have hdenom_mid_pos : (0 : ℝ) < (k : ℝ) + (n : ℝ) * t := by positivity
    have hεn_le_sup : εn ≤ tailSupEps m (k + 1) := by
      have hk1_le_n : k + 1 ≤ n := by omega
      refine le_csSup (bddAbove_range_epsTerm hm_pos hm_growth (k + 1)) ⟨n - (k + 1), ?_⟩
      dsimp only
      congr 1
      omega
    have hsup_nonneg : 0 ≤ tailSupEps m (k + 1) :=
      tailSupEps_nonneg hm_pos hm_growth (by omega)
    have harg1_pos : 0 < ((k : ℝ) / ((k - 2 : ℕ) : ℝ)) := by
      have : 1 ≤ k - 2 := by omega
      positivity
    have harg2_pos : 0 < (((k + 3 : ℕ) : ℝ) / (k : ℝ)) := by positivity
    have hexp_eta :
        Real.exp (etaSeq m (k + 1)) =
          ((k : ℝ) / ((k - 2 : ℕ) : ℝ)) * (((k + 3 : ℕ) : ℝ) / (k : ℝ)) *
            Real.exp (tailSupEps m (k + 1)) := by
      have h1 : (((k + 1 - 1 : ℕ) : ℝ) / ((k + 1 - 3 : ℕ) : ℝ)) =
          ((k : ℝ) / ((k - 2 : ℕ) : ℝ)) := by
        congr 2
      have h2 : (((k + 1 + 2 : ℕ) : ℝ) / ((k + 1 - 1 : ℕ) : ℝ)) =
          (((k + 3 : ℕ) : ℝ) / (k : ℝ)) := by
        congr 2
      rw [etaSeq_def, h1, h2, Real.exp_add, Real.exp_add, Real.exp_log harg1_pos,
        Real.exp_log harg2_pos]
      rfl
    refine ⟨?_, ?_⟩
    · refine le_trans ?_ hlow_exp
      have hd_kl2_pos : (0 : ℝ) < ((k + l - 2 : ℕ) : ℝ) := by
        have : 1 ≤ k + l - 2 := by omega
        positivity
      have hd_kl2_le : ((k + l - 2 : ℕ) : ℝ) ≤ (k : ℝ) + (n : ℝ) * t := by
        have hcast : ((k + l - 2 : ℕ) : ℝ) = (k : ℝ) + (l : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_ofNat]
        linarith
      have hfrac_le :
          ((k - 2 : ℕ) : ℝ) / ((k : ℝ) + (n : ℝ) * t) ≤
            ((k - 2 : ℕ) : ℝ) / ((k + l - 2 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hd_kl2_pos hd_kl2_le
      have hexp_neg_eta :
          Real.exp (-(etaSeq m (k + 1))) ≤
            (((k - 2 : ℕ) : ℝ) / (k : ℝ)) * Real.exp (-εn) := by
        rw [Real.exp_neg, hexp_eta, mul_inv, mul_inv, inv_div, inv_div, ← Real.exp_neg]
        have hle1 : (k : ℝ) / ((k + 3 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast (by omega : k ≤ k + 3)
        have hle2 : Real.exp (-tailSupEps m (k + 1)) ≤ Real.exp (-εn) :=
          Real.exp_le_exp.mpr (neg_le_neg hεn_le_sup)
        calc (((k - 2 : ℕ) : ℝ) / (k : ℝ)) * ((k : ℝ) / ((k + 3 : ℕ) : ℝ)) *
                Real.exp (-tailSupEps m (k + 1))
            ≤ (((k - 2 : ℕ) : ℝ) / (k : ℝ)) * 1 * Real.exp (-εn) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hle1 (by positivity)) hle2
                (Real.exp_pos _).le (by positivity)
          _ = (((k - 2 : ℕ) : ℝ) / (k : ℝ)) * Real.exp (-εn) := by ring
      have hcoeff_le :
          Real.exp (-(etaSeq m (k + 1))) * ((k : ℝ) / ((k : ℝ) + (n : ℝ) * t)) ≤
            (((k - 2 : ℕ) : ℝ) / ((k + l - 2 : ℕ) : ℝ)) * Real.exp (-εn) := by
        calc Real.exp (-(etaSeq m (k + 1))) * ((k : ℝ) / ((k : ℝ) + (n : ℝ) * t))
            ≤ ((((k - 2 : ℕ) : ℝ) / (k : ℝ)) * Real.exp (-εn)) *
                ((k : ℝ) / ((k : ℝ) + (n : ℝ) * t)) :=
              mul_le_mul_of_nonneg_right hexp_neg_eta (by positivity)
          _ = (((k - 2 : ℕ) : ℝ) / ((k : ℝ) + (n : ℝ) * t)) * Real.exp (-εn) := by
              field_simp [hk_pos.ne', hdenom_mid_pos.ne']
          _ ≤ (((k - 2 : ℕ) : ℝ) / ((k + l - 2 : ℕ) : ℝ)) * Real.exp (-εn) :=
              mul_le_mul_of_nonneg_right hfrac_le (Real.exp_pos _).le
      rw [hεn_eq] at hcoeff_le
      exact mul_le_mul_of_nonneg_right hcoeff_le ((r n).2.2 _).le
    · refine hupp_exp.trans ?_
      have hd_kl1_ge : (k : ℝ) + (n : ℝ) * t ≤ ((k + l + 1 : ℕ) : ℝ) := by
        have hcast : ((k + l + 1 : ℕ) : ℝ) = (k : ℝ) + (l : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
        linarith
      have hfrac_le :
          ((k + 3 : ℕ) : ℝ) / ((k + l + 1 : ℕ) : ℝ) ≤
            ((k + 3 : ℕ) : ℝ) / ((k : ℝ) + (n : ℝ) * t) :=
        div_le_div_of_nonneg_left (by positivity) hdenom_mid_pos hd_kl1_ge
      have hexp_ge :
          (((k + 3 : ℕ) : ℝ) / (k : ℝ)) * Real.exp εn ≤ Real.exp (etaSeq m (k + 1)) := by
        rw [hexp_eta]
        have h1_le : (1 : ℝ) ≤ (k : ℝ) / ((k - 2 : ℕ) : ℝ) := by
          rw [one_le_div (Nat.cast_pos.mpr (by omega))]
          exact_mod_cast (by omega : k - 2 ≤ k)
        have h2_le : Real.exp εn ≤ Real.exp (tailSupEps m (k + 1)) :=
          Real.exp_le_exp.mpr hεn_le_sup
        calc (((k + 3 : ℕ) : ℝ) / (k : ℝ)) * Real.exp εn
            = 1 * (((k + 3 : ℕ) : ℝ) / (k : ℝ)) * Real.exp εn := by ring
          _ ≤ ((k : ℝ) / ((k - 2 : ℕ) : ℝ)) * (((k + 3 : ℕ) : ℝ) / (k : ℝ)) *
                Real.exp (tailSupEps m (k + 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right h1_le (by positivity)) h2_le
                (Real.exp_pos _).le (by positivity)
      have hcoeff_le :
          (((k + 3 : ℕ) : ℝ) / ((k + l + 1 : ℕ) : ℝ)) * Real.exp εn ≤
            Real.exp (etaSeq m (k + 1)) * ((k : ℝ) / ((k : ℝ) + (n : ℝ) * t)) := by
        calc (((k + 3 : ℕ) : ℝ) / ((k + l + 1 : ℕ) : ℝ)) * Real.exp εn
            ≤ (((k + 3 : ℕ) : ℝ) / ((k : ℝ) + (n : ℝ) * t)) * Real.exp εn :=
              mul_le_mul_of_nonneg_right hfrac_le (Real.exp_pos _).le
          _ = ((((k + 3 : ℕ) : ℝ) / (k : ℝ)) * Real.exp εn) *
                ((k : ℝ) / ((k : ℝ) + (n : ℝ) * t)) := by
              field_simp [hk_pos.ne', hdenom_mid_pos.ne']
          _ ≤ Real.exp (etaSeq m (k + 1)) * ((k : ℝ) / ((k : ℝ) + (n : ℝ) * t)) :=
              mul_le_mul_of_nonneg_right hexp_ge (by positivity)
      have hεn_pos_eq : εn = 3 * ((m n : ℝ))⁻¹ * (n : ℝ) * Real.log (n : ℝ) := rfl
      rw [hεn_pos_eq] at hcoeff_le
      exact mul_le_mul_of_nonneg_right hcoeff_le ((r n).2.2 _).le

end AsymptoticDerivativeRoots

end Papers.arxiv_2506_06263
