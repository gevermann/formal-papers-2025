module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Villa-Morales, Manuel Ramírez-Aranda,
   "An Application of Fractional Calculus to Column Theory", arXiv:2507.00021 (v1),
   https://arxiv.org/abs/2507.00021. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.CaputoCeil
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Left-Sided Caputo Fractional Derivative and Basic Calculus Rules

Formalizes Section 2 (`\label{FRC}`, eqs. `\label{derpot}`,
and `\label{ddetheta}`) of José Villa-Morales and Manuel Ramírez-Aranda, *An Application of
Fractional Calculus to Column Theory* (`arXiv:2507.00021v1`):

1. **Definition (`caputoDerivLeft`)**: defines the left-sided Caputo fractional derivative
   $(D_{0+}^\beta y)(x)$ anchored at $0$ as an abbreviation for
   `MeasureTheory.caputoDerivCeil β 0 y x` from
   `PaperLib.Analysis.FractionalCalculus.CaputoCeil`, which agrees with
   `MeasureTheory.caputoDerivOrder (Nat.floor β + 1) β 0 y x` when
   $\beta \in [0, \infty) \setminus \mathbb{N}$ (`caputoDerivLeft_of_not_nat`) and with
   `iteratedDeriv m y x` when $\beta = m \in \mathbb{N}$ (`caputoDerivLeft_natCast`).
2. **Monomial power rules (`caputoDerivLeft_pow_of_lt`, `caputoDerivLeft_pow_of_ge`)**: proves
   $(D_{0+}^\beta (t \mapsto t^p))(x) = 0$ whenever $p < \beta$ and
   $(D_{0+}^\beta (t \mapsto t^p))(x) = \frac{\Gamma(p+1)}{\Gamma(p+1-\beta)} x^{p-\beta}$
   whenever $\beta \le p$ and $x > 0$, uniformly across integer and non-integer orders $\beta > 0$,
   together with the $(1 + \alpha)$-order specializations `caputoDerivLeft_one_add_id` and
   `caputoDerivLeft_one_add_pow_odd`.
3. **Linearity, constant-shift, order-shift, and affine rules (`caputoDerivLeft_const`,
   `caputoDerivLeft_const_smul`, `caputoDerivLeft_add`, `caputoDerivLeft_const_add`,
   `caputoDerivLeft_deriv`, `caputoDerivLeft_sub_const`, `caputoDerivLeft_tangentChord`)**:
   establishes vanishing on constants, homogeneity, additivity for $C^{\lceil \beta \rceil}$
   functions, invariance $D_{0+}^\alpha(c + \theta) = D_{0+}^\alpha\theta$ and the order-shift
   identity $D_{0+}^\alpha y' = D_{0+}^{1+\alpha} y$ for $\alpha \in (0, 1]$,
   the affine evaluation $(D_{0+}^\alpha (t \mapsto t - c))(z) =
   \frac{z^{1-\alpha}}{\Gamma(2-\alpha)}$
   for $\alpha \in (0, 1]$ and $z > 0$, and the scaled tangent-chord derivative
   `caputoDerivLeft_tangentChord`.
4. **Tangent-line signed chord identity (`tangentLine`, `signedTangentSegment_eq`)**: defines
   $L(z) = y + y'(z - x)$ and proves the signed chord length identity
   $\pm\sqrt{(z - x)^2 + (L(z) - y)^2} = \sqrt{1 + (y')^2}\,(z - x)$.
-/

public section

namespace Papers.arxiv_2507_00021

open Filter MeasureTheory Set
open scoped Topology

/-- Left-sided Caputo fractional derivative $(D_{0+}^\beta y)(x)$ anchored at $0$, defined by
reusing `MeasureTheory.caputoDerivCeil β 0 y x` (which equals
$\frac{1}{\Gamma(n - \beta)} \int_0^x y^{(n)}(t)(x - t)^{n - \beta - 1}\,\mathrm{d}t$ with
$n = \lfloor \beta \rfloor + 1$ for $\beta \in [0, \infty) \setminus \mathbb{N}$ and the classical
$m$-th derivative $y^{(m)}(x)$ when $\beta = m \in \mathbb{N}$). -/
noncomputable abbrev caputoDerivLeft (β : ℝ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  MeasureTheory.caputoDerivCeil β 0 y x

/-- Definitional evaluation of `caputoDerivLeft` at non-integer orders
$\beta \in [0, \infty) \setminus \mathbb{N}$. -/
theorem caputoDerivLeft_of_not_nat {β : ℝ} (hβ0 : 0 ≤ β) (hβ : ¬ ∃ m : ℕ, β = m) (y : ℝ → ℝ)
    (x : ℝ) :
    caputoDerivLeft β y x = MeasureTheory.caputoDerivOrder (Nat.floor β + 1) β 0 y x := by
  have hceil : Nat.ceil β = Nat.floor β + 1 := by
    refine le_antisymm (Nat.ceil_le_floor_add_one β) ?_
    by_contra hlt
    have hle1 : (Nat.ceil β : ℝ) ≤ (Nat.floor β : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil β ≤ Nat.floor β)
    have hle2 : (Nat.floor β : ℝ) ≤ β := Nat.floor_le hβ0
    have hle3 : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
    exact hβ ⟨Nat.ceil β, by linarith⟩
  have hne : β ≠ (Nat.ceil β : ℝ) := fun h ↦ hβ ⟨Nat.ceil β, h⟩
  rw [caputoDerivLeft, MeasureTheory.caputoDerivCeil_def]
  split_ifs with h
  · exact absurd h hne
  · rw [hceil]

/-- Evaluation of `caputoDerivLeft` at natural-number orders $\beta = m \in \mathbb{N}$. -/
theorem caputoDerivLeft_natCast (m : ℕ) (y : ℝ → ℝ) (x : ℝ) :
    caputoDerivLeft (m : ℝ) y x = iteratedDeriv m y x :=
  MeasureTheory.caputoDerivCeil_natCast m 0 y x

private lemma descFactorial_mul_factorial_self (p m : ℕ) (hm : m ≤ p) :
    p.descFactorial m * (p - m).factorial = p.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, mul_comm (p - m) (p.descFactorial m), mul_assoc,
      show p - (m + 1) = p - m - 1 by omega,
      Nat.mul_factorial_pred (by omega : p - m ≠ 0), ih (by omega)]

/-- Monomial vanishing rule for `caputoDerivLeft`: for $\beta > 0$ and $p \in \mathbb{N}$ with
$p < \beta$, $(D_{0+}^\beta (t \mapsto t^p))(x) = 0$. -/
theorem caputoDerivLeft_pow_of_lt {β : ℝ} (hβ0 : 0 < β) {p : ℕ} (hp : (p : ℝ) < β) (x : ℝ) :
    caputoDerivLeft β (fun t : ℝ ↦ t ^ p) x = 0 := by
  by_cases hnat : ∃ m : ℕ, β = m
  · rcases hnat with ⟨m, rfl⟩
    have hpm : p < m := Nat.cast_lt.mp hp
    rw [caputoDerivLeft_natCast, iteratedDeriv_pow, Nat.descFactorial_of_lt hpm, Nat.cast_zero,
      zero_mul]
  · have hp_lt : p < Nat.floor β + 1 := by
      by_contra hle
      rw [not_lt] at hle
      have hlt : Nat.floor β < p := by omega
      rw [Nat.floor_lt hβ0.le] at hlt
      linarith
    rw [caputoDerivLeft_of_not_nat hβ0.le hnat, MeasureTheory.caputoDerivOrder_def]
    have hid : iteratedDeriv (Nat.floor β + 1) (fun t : ℝ ↦ t ^ p) = 0 := by
      ext t
      rw [iteratedDeriv_pow, Nat.descFactorial_of_lt hp_lt, Nat.cast_zero, zero_mul, Pi.zero_apply]
    rw [hid, MeasureTheory.riemannLiouvilleIntegral_zero]

/-- Monomial power rule for `caputoDerivLeft`: for $\beta > 0$, $p \in \mathbb{N}$ with
$\beta \le p$, and $x > 0$,
$(D_{0+}^\beta (t \mapsto t^p))(x) = \frac{\Gamma(p+1)}{\Gamma(p+1-\beta)} x^{p-\beta}$. -/
theorem caputoDerivLeft_pow_of_ge {β : ℝ} (hβ0 : 0 < β) {p : ℕ} (hp : β ≤ (p : ℝ)) {x : ℝ}
    (hx : 0 < x) :
    caputoDerivLeft β (fun t : ℝ ↦ t ^ p) x =
      Real.Gamma ((p : ℝ) + 1) / Real.Gamma ((p : ℝ) + 1 - β) * x ^ ((p : ℝ) - β) := by
  by_cases hnat : ∃ m : ℕ, β = m
  · rcases hnat with ⟨m, rfl⟩
    have hm_le : m ≤ p := Nat.cast_le.mp hp
    rw [caputoDerivLeft_natCast, iteratedDeriv_pow]
    have hgamma : Real.Gamma ((p : ℝ) + 1) / Real.Gamma ((p : ℝ) + 1 - (m : ℝ)) =
        (p.descFactorial m : ℝ) := by
      have hsub : (p : ℝ) + 1 - (m : ℝ) = ((p - m : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub hm_le]
        ring
      have hfac_prod : (p.descFactorial m : ℝ) * (((p - m).factorial : ℕ) : ℝ) =
          (p.factorial : ℝ) := by
        exact_mod_cast descFactorial_mul_factorial_self p m hm_le
      have hfac_ne : (((p - m).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p - m))
      rw [hsub, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, ← hfac_prod]
      field_simp [hfac_ne]
    have hrpow : x ^ ((p : ℝ) - (m : ℝ)) = x ^ (p - m) := by
      rw [← Nat.cast_sub hm_le, Real.rpow_natCast]
    rw [hgamma, hrpow]
  · have hp_ge : Nat.floor β + 1 ≤ p := by
      by_contra hlt
      have hle1 : (p : ℝ) ≤ (Nat.floor β : ℝ) := by
        exact_mod_cast (by omega : p ≤ Nat.floor β)
      have hle2 : (Nat.floor β : ℝ) ≤ β := Nat.floor_le hβ0.le
      exact hnat ⟨Nat.floor β, by linarith⟩
    rw [caputoDerivLeft_of_not_nat hβ0.le hnat, MeasureTheory.caputoDerivOrder_def]
    set n : ℕ := Nat.floor β + 1
    have hn_gt : β < (n : ℝ) := by
      have := Nat.lt_floor_add_one β
      simpa [n] using this
    have hn_pos : 0 < (n : ℝ) - β := sub_pos.mpr hn_gt
    have hid : iteratedDeriv n (fun t : ℝ ↦ t ^ p) =
        ((p.descFactorial n : ℝ) • fun t : ℝ ↦ (t - 0) ^ ((p - n : ℕ) : ℝ)) := by
      ext t
      rw [iteratedDeriv_pow, Pi.smul_apply, smul_eq_mul, sub_zero, Real.rpow_natCast]
    rw [hid, MeasureTheory.riemannLiouvilleIntegral_const_smul,
      MeasureTheory.riemannLiouvilleIntegral_sub_rpow hn_pos
        (by linarith [Nat.cast_nonneg (α := ℝ) (p - n)] : (-1 : ℝ) < ((p - n : ℕ) : ℝ)) hx,
      sub_zero, smul_eq_mul]
    have hsub_cast : ((p - n : ℕ) : ℝ) = (p : ℝ) - (n : ℝ) := Nat.cast_sub hp_ge
    have hexp1 : ((p - n : ℕ) : ℝ) + 1 = (p : ℝ) + 1 - (n : ℝ) := by rw [hsub_cast]; ring
    have hexp2 : (n : ℝ) - β + ((p - n : ℕ) : ℝ) + 1 = (p : ℝ) + 1 - β := by rw [hsub_cast]; ring
    have hexp3 : (n : ℝ) - β + ((p - n : ℕ) : ℝ) = (p : ℝ) - β := by rw [hsub_cast]; ring
    rw [hexp1, hexp2, hexp3]
    have hgamma_fac : (p.descFactorial n : ℝ) * Real.Gamma ((p : ℝ) + 1 - (n : ℝ)) =
        Real.Gamma ((p : ℝ) + 1) := by
      have hsub2 : (p : ℝ) + 1 - (n : ℝ) = ((p - n : ℕ) : ℝ) + 1 := by
        rw [hsub_cast]
        ring
      rw [hsub2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
      exact_mod_cast descFactorial_mul_factorial_self p n hp_ge
    calc (p.descFactorial n : ℝ) *
          (Real.Gamma ((p : ℝ) + 1 - (n : ℝ)) / Real.Gamma ((p : ℝ) + 1 - β) * x ^ ((p : ℝ) - β))
        = ((p.descFactorial n : ℝ) * Real.Gamma ((p : ℝ) + 1 - (n : ℝ))) /
            Real.Gamma ((p : ℝ) + 1 - β) * x ^ ((p : ℝ) - β) := by ring
      _ = Real.Gamma ((p : ℝ) + 1) / Real.Gamma ((p : ℝ) + 1 - β) * x ^ ((p : ℝ) - β) := by
          rw [hgamma_fac]

/-- Vanishing of `caputoDerivLeft` on constant functions for every $\beta > 0$. -/
theorem caputoDerivLeft_const {β : ℝ} (hβ0 : 0 < β) (c x : ℝ) :
    caputoDerivLeft β (fun _ : ℝ ↦ c) x = 0 :=
  MeasureTheory.caputoDerivCeil_const hβ0 0 c x

/-- Homogeneity of `caputoDerivLeft` under scalar multiplication. -/
theorem caputoDerivLeft_const_smul (β c : ℝ) (y : ℝ → ℝ) (x : ℝ) :
    caputoDerivLeft β (fun t : ℝ ↦ c * y t) x = c * caputoDerivLeft β y x :=
  MeasureTheory.caputoDerivCeil_const_smul β 0 c y x

/-- Additivity of `caputoDerivLeft` for $C^{\lceil \beta \rceil}$ functions when $\beta > 0$. -/
theorem caputoDerivLeft_add {β : ℝ} (hβ0 : 0 < β) {y₁ y₂ : ℝ → ℝ}
    (hy₁ : ContDiff ℝ (Nat.ceil β) y₁) (hy₂ : ContDiff ℝ (Nat.ceil β) y₂) (x : ℝ) :
    caputoDerivLeft β (fun t : ℝ ↦ y₁ t + y₂ t) x =
      caputoDerivLeft β y₁ x + caputoDerivLeft β y₂ x := by
  by_cases hnat : ∃ m : ℕ, β = m
  · rcases hnat with ⟨m, rfl⟩
    rw [Nat.ceil_natCast] at hy₁ hy₂
    rw [caputoDerivLeft_natCast, caputoDerivLeft_natCast, caputoDerivLeft_natCast]
    exact iteratedDeriv_add hy₁.contDiffAt hy₂.contDiffAt
  · have hceil : Nat.ceil β = Nat.floor β + 1 := by
      refine le_antisymm (Nat.ceil_le_floor_add_one β) ?_
      by_contra hlt
      have hle1 : (Nat.ceil β : ℝ) ≤ (Nat.floor β : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil β ≤ Nat.floor β)
      have hle2 : (Nat.floor β : ℝ) ≤ β := Nat.floor_le hβ0.le
      have hle3 : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
      exact hnat ⟨Nat.ceil β, by linarith⟩
    rw [hceil] at hy₁ hy₂
    set n : ℕ := Nat.floor β + 1
    rw [caputoDerivLeft_of_not_nat hβ0.le hnat, caputoDerivLeft_of_not_nat hβ0.le hnat,
      caputoDerivLeft_of_not_nat hβ0.le hnat, MeasureTheory.caputoDerivOrder_def,
      MeasureTheory.caputoDerivOrder_def, MeasureTheory.caputoDerivOrder_def]
    have hid : iteratedDeriv n (fun t : ℝ ↦ y₁ t + y₂ t) =
        iteratedDeriv n y₁ + iteratedDeriv n y₂ := by
      ext t
      exact iteratedDeriv_add hy₁.contDiffAt hy₂.contDiffAt
    have hn_pos : 0 < (n : ℝ) - β := sub_pos.mpr (by exact_mod_cast Nat.lt_floor_add_one β)
    have hint₁ : MeasureTheory.RiemannLiouvilleIntegrable ((n : ℝ) - β) 0
        (iteratedDeriv n y₁) x :=
      MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hn_pos
        hy₁.continuous_iteratedDeriv'.continuousOn
    have hint₂ : MeasureTheory.RiemannLiouvilleIntegrable ((n : ℝ) - β) 0
        (iteratedDeriv n y₂) x :=
      MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable hn_pos
        hy₂.continuous_iteratedDeriv'.continuousOn
    rw [hid, MeasureTheory.riemannLiouvilleIntegral_add hint₁ hint₂]

/-- Additivity of `caputoDerivLeft` on $(0, l)$ for $C^{\lceil \beta \rceil}$ functions on
$[0, l]$. -/
theorem caputoDerivLeft_add_of_contDiffOn {β l x : ℝ} {y₁ y₂ : ℝ → ℝ}
    (hy₁ : ContDiffOn ℝ (Nat.ceil β) y₁ (Icc 0 l))
    (hy₂ : ContDiffOn ℝ (Nat.ceil β) y₂ (Icc 0 l)) (hx : x ∈ Ioo 0 l) :
    caputoDerivLeft β (fun t : ℝ ↦ y₁ t + y₂ t) x =
      caputoDerivLeft β y₁ x + caputoDerivLeft β y₂ x :=
  MeasureTheory.caputoDerivCeil_add_of_contDiffOn hy₁ hy₂ hx

/-- Invariance of `caputoDerivLeft` under addition of a constant for $\alpha \in (0, 1]$
(left-hand equality in eq. `\label{ddetheta}`):
$(D_{0+}^\alpha (t \mapsto c + \theta(t)))(z) = (D_{0+}^\alpha \theta)(z)$. -/
theorem caputoDerivLeft_const_add {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (c : ℝ) {θ : ℝ → ℝ}
    (z : ℝ) :
    caputoDerivLeft α (fun t : ℝ ↦ c + θ t) z = caputoDerivLeft α θ z := by
  dsimp only [caputoDerivLeft]
  rcases eq_or_lt_of_le hα1 with rfl | hα_lt
  · rw [MeasureTheory.caputoDerivCeil_one, MeasureTheory.caputoDerivCeil_one, deriv_const_add]
  · rw [MeasureTheory.caputoDerivCeil_eq_caputoDeriv hα0 hα_lt,
      MeasureTheory.caputoDerivCeil_eq_caputoDeriv hα0 hα_lt, MeasureTheory.caputoDeriv_def,
      MeasureTheory.caputoDeriv_def]
    have hderiv : deriv (fun t : ℝ ↦ c + θ t) = deriv θ := by
      ext t
      exact deriv_const_add c
    rw [hderiv]

/-- Order-shift identity for `caputoDerivLeft` (right-hand equality in eq. `\label{ddetheta}`):
for every $\alpha \in (0, 1]$, $y : \mathbb{R} \to \mathbb{R}$, and $z \in \mathbb{R}$,
$(D_{0+}^\alpha y')(z) = (D_{0+}^{1 + \alpha} y)(z)$. -/
theorem caputoDerivLeft_deriv {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (y : ℝ → ℝ) (z : ℝ) :
    caputoDerivLeft α (deriv y) z = caputoDerivLeft (1 + α) y z := by
  rcases eq_or_lt_of_le hα1 with rfl | hα_lt
  · have h1 : (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
    have h2 : (1 + (1 : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2, h1, caputoDerivLeft_natCast, caputoDerivLeft_natCast]
    exact (congr_fun (iteratedDeriv_succ' (n := 1) (f := y)) z).symm
  · have hnot_nat₁ : ¬ ∃ m : ℕ, α = m := by
      rintro ⟨m, rfl⟩
      have hm0 : 0 < m := Nat.cast_pos.mp hα0
      have hm1 : m < 1 := by exact_mod_cast hα_lt
      omega
    have hnot_nat₂ : ¬ ∃ m : ℕ, 1 + α = m := by
      rintro ⟨m, hm⟩
      have hm1 : 1 < m := by exact_mod_cast (by linarith : (1 : ℝ) < (m : ℝ))
      have hm2 : m < 2 := by exact_mod_cast (by linarith : (m : ℝ) < (2 : ℝ))
      omega
    have hfl₁ : Nat.floor α = 0 :=
      (Nat.floor_eq_iff hα0.le).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    have hfl₂ : Nat.floor (1 + α) = 1 :=
      (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    rw [caputoDerivLeft_of_not_nat hα0.le hnot_nat₁,
      caputoDerivLeft_of_not_nat (by linarith) hnot_nat₂, hfl₁, hfl₂,
      MeasureTheory.caputoDerivOrder_def, MeasureTheory.caputoDerivOrder_def]
    have hexp : ((1 + 1 : ℕ) : ℝ) - (1 + α) = ((0 + 1 : ℕ) : ℝ) - α := by push_cast; ring
    have hiter : iteratedDeriv (1 + 1) y = iteratedDeriv (0 + 1) (deriv y) :=
      iteratedDeriv_succ'
    rw [hexp, hiter]

/-- Evaluation of `caputoDerivLeft` on the shifted coordinate $t \mapsto t - c$ for
$\alpha \in (0, 1]$ and $z > 0$ (eq. `\label{deriS}`):
$(D_{0+}^\alpha (t \mapsto t - c))(z) = \frac{z^{1 - \alpha}}{\Gamma(2 - \alpha)}$. -/
theorem caputoDerivLeft_sub_const {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (c : ℝ) {z : ℝ}
    (hz : 0 < z) :
    caputoDerivLeft α (fun t : ℝ ↦ t - c) z = z ^ (1 - α) / Real.Gamma (2 - α) := by
  have hfun : (fun t : ℝ ↦ t - c) = fun t : ℝ ↦ (-c) + t := by
    ext t
    ring
  rw [hfun, caputoDerivLeft_const_add hα0 hα1 (-c) z, caputoDerivLeft,
    MeasureTheory.caputoDerivCeil_id hα0 hα1 hz]
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [hG2, one_div, div_eq_mul_inv, mul_comm]

/-- Scaled tangent-chord Caputo derivative evaluation (eqs. `\label{apxlarc}` and `\label{deriS}`):
for $\alpha \in (0, 1]$ and $z > 0$,
$(D_{0+}^\alpha (t \mapsto \sqrt{1 + (y')^2}\,(t - x)))(z) =
\frac{\sqrt{1 + (y')^2}}{\Gamma(2 - \alpha)} z^{1 - \alpha}$. -/
theorem caputoDerivLeft_tangentChord {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (y' x : ℝ)
    {z : ℝ} (hz : 0 < z) :
    caputoDerivLeft α (fun t : ℝ ↦ Real.sqrt (1 + y' ^ 2) * (t - x)) z =
      Real.sqrt (1 + y' ^ 2) / Real.Gamma (2 - α) * z ^ (1 - α) := by
  rw [caputoDerivLeft_const_smul α (Real.sqrt (1 + y' ^ 2)) (fun t : ℝ ↦ t - x) z,
    caputoDerivLeft_sub_const hα0 hα1 x hz]
  ring

/-- For every $\alpha \in (0, 1]$ and $x \in \mathbb{R}$, $(D_{0+}^{1+\alpha} t)(x) = 0$. -/
theorem caputoDerivLeft_one_add_id {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (x : ℝ) :
    caputoDerivLeft (1 + α) (fun t : ℝ ↦ t) x = 0 := by
  have hpow : (fun t : ℝ ↦ t) = fun t : ℝ ↦ t ^ 1 := by ext t; ring
  rw [hpow]
  rcases eq_or_lt_of_le hα1 with rfl | hlt
  · exact caputoDerivLeft_pow_of_lt (by norm_num) (by norm_num) x
  · exact caputoDerivLeft_pow_of_lt (by linarith) (by push_cast; linarith) x

/-- For every $\alpha \in (0, 1]$, $k \ge 1$, and $x > 0$,
$(D_{0+}^{1+\alpha} t^{2k+1})(x) = \frac{\Gamma(2k+2)}{\Gamma(2k+1-\alpha)} x^{2k-\alpha}$. -/
theorem caputoDerivLeft_one_add_pow_odd {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    caputoDerivLeft (1 + α) (fun t : ℝ ↦ t ^ (2 * k + 1)) x =
      Real.Gamma (2 * (k : ℝ) + 2) / Real.Gamma (2 * (k : ℝ) + 1 - α) *
        x ^ (2 * (k : ℝ) - α) := by
  have hle : 1 + α ≤ ((2 * k + 1 : ℕ) : ℝ) := by
    push_cast
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have heval := caputoDerivLeft_pow_of_ge (by linarith) hle hx
  push_cast at heval
  rw [heval]
  ring_nf

/-- Tangent line $L(z) = y + y'(z - x)$ to a curve at $(x, y)$ with slope $y'$. -/
def tangentLine (y y' x z : ℝ) : ℝ :=
  y + y' * (z - x)

/-- Definitional evaluation of `tangentLine`. -/
@[simp]
theorem tangentLine_apply (y y' x z : ℝ) : tangentLine y y' x z = y + y' * (z - x) := by
  unfold tangentLine
  rfl

/-- Exact signed chord length along the tangent line $L(z) = y + y'(z - x)$ (eq. `\label{apxlarc}`):
$\pm\sqrt{(z - x)^2 + (L(z) - y)^2} = \sqrt{1 + (y')^2}\,(z - x)$, with minus for $z < x$ and plus
for $x \le z$. -/
theorem signedTangentSegment_eq (y y' x z : ℝ) :
    (if z < x then -Real.sqrt ((z - x) ^ 2 + (tangentLine y y' x z - y) ^ 2)
      else Real.sqrt ((z - x) ^ 2 + (tangentLine y y' x z - y) ^ 2)) =
      Real.sqrt (1 + y' ^ 2) * (z - x) := by
  have hsq : (z - x) ^ 2 + (tangentLine y y' x z - y) ^ 2 = (1 + y' ^ 2) * (z - x) ^ 2 := by
    simp only [tangentLine_apply]
    ring
  have hnonneg : 0 ≤ 1 + y' ^ 2 := by positivity
  rw [hsq, Real.sqrt_mul hnonneg, Real.sqrt_sq_eq_abs]
  split_ifs with hzx
  · rw [abs_of_neg (sub_neg.mpr hzx)]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hzx))]

end Papers.arxiv_2507_00021
