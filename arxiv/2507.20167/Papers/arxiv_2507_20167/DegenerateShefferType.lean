module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Degenerate
   Sheffer-type polynomials and degenerate Sheffer polynomials associated with a random variable",
   arXiv:2507.20167, https://arxiv.org/abs/2507.20167. Original paper copyright (c) 2025 Taekyun Kim
   and Dae San Kim, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or arXiv is implied. See README.md.
-/

public import Papers.arxiv_2507_20167.HigherOrderDegenerate

/-!
# Degenerate Sheffer-Type Polynomials

Formalization of the degenerate Sheffer-type polynomials $T_{n,\lambda}^{(a,b)}(x)$ in Section 2
of Taekyun Kim and Dae San Kim, *Degenerate Sheffer-type polynomials and degenerate Sheffer
polynomials associated with a random variable*
(`TK_Kim_136.tex`, `arXiv:2507.20167`), covering Eq. (18),
Proposition 2.5, Theorems 2.6–2.8, real continuity and $\lambda \to 0$ limits, the real-analytic
exponential generating function, and non-vacuity witnesses.

## Main declarations

- **Formal generating series (`PowerSeries`)**: `degenerateShefferTypeNumSeries`,
  `degenerateShefferTypeSeries`, `degenerateShefferTypeSeries_add`,
  `degenerateShefferTypeSeries_sub_add_one`,
  `degenerateShefferTypeSeries_add_one_add`,
  `rescale_two_degenerateBernoulliSeries_half`.
- **Degenerate Sheffer-type polynomials & numbers (`Sheffer`)**:
  `degenerateShefferType`, `degenerateShefferTypeNum`,
  `shefferTypePoly`, `degenerateShefferType_add`,
  `degenerateShefferType_eq_sum_choose`,
  `degenerateShefferType_eq_sum_choose_degenerateBernoulli`,
  `degenerateShefferType_eq_sum_choose_degenerateEuler`,
  `two_pow_mul_degenerateBernoulli_half`, `degenerateShefferType_add_one_sub`,
  `degenerateShefferType_add_one_add`.
- **Real continuity, $\lambda \to 0$ limits, analytic EGF, and witnesses (`Real`, `Sheffer`)**:
  `continuous_degenerateShefferType`, `tendsto_degenerateShefferType_zero`,
  `degenerateShefferTypeGenFun`, `analyticAt_degenerateShefferTypeGenFun_zero`,
  `eventually_hasSum_degenerateShefferType`, `exists_degenerateShefferType_witness`.

## Source correspondence

- **Section 2, Eq. (18) (`lines 286–290`)**:
  `degenerateShefferTypeNumSeries`, `degenerateShefferTypeSeries`,
  `degenerateShefferType`, `degenerateShefferTypeNum`,
  `degenerateShefferTypeGenFun`, `eventually_hasSum_degenerateShefferType`.
- **Section 2, Proposition 2.5 (`lines 292–301`)**:
  `degenerateShefferType_add`, `degenerateShefferType_eq_sum_choose`.
- **Section 2, Theorem 2.6 (`lines 315–321`, Eqs. (19)–(20))**:
  `degenerateShefferType_eq_sum_choose_degenerateBernoulli`,
  `degenerateShefferType_eq_sum_choose_degenerateEuler`.
- **Section 2, Theorem 2.7 (`lines 329–334`, Eq. (21))**:
  `two_pow_mul_degenerateBernoulli_half`.
- **Section 2, Theorem 2.8 (`lines 342–347`, Eqs. (22)–(23))**:
  `degenerateShefferType_add_one_sub`.
-/

namespace Papers.arxiv_2507_20167

@[expose] public section

open Finset Polynomial PowerSeries Bernoulli RingHom
open scoped Polynomial PowerSeries Topology

private lemma ratCast_mul_factorial_inv_eq'' {R : Type*} [CommRing R] [Algebra ℚ R]
    {n k : ℕ} (hkn : k ≤ n) :
    algebraMap ℚ R (n.factorial : ℚ) * algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
        algebraMap ℚ R (((n - k).factorial : ℚ)⁻¹) = (n.choose k : R) := by
  have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  rw [← map_mul, ← map_mul, ← map_natCast (algebraMap ℚ R)]
  congr 1; field_simp [hk0, hnk0]; linarith

/-! ### Formal generating series for degenerate Sheffer-type polynomials -/

section DegenerateShefferTypeSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R] [BinomialRing R]

/-- Formal exponential generating series
$\sum_{n=0}^{\infty} \frac{T_{n,\lambda}^{(a,b)}(0)}{n!} X^n
= \left(\frac{X}{e_\lambda(X) - 1}\right)^a \left(\frac{2}{e_\lambda(X) + 1}\right)^b
\in R\llbracket X \rrbracket$ of the degenerate Sheffer-type numbers. -/
noncomputable def degenerateShefferTypeNumSeries (lam a b : R) : R⟦X⟧ :=
  degenerateBernoulliOrderNumSeries lam a * degenerateEulerOrderNumSeries lam b

/-- Definitional formula for `degenerateShefferTypeNumSeries`. -/
theorem degenerateShefferTypeNumSeries_def (lam a b : R) :
    degenerateShefferTypeNumSeries lam a b =
      degenerateBernoulliOrderNumSeries lam a * degenerateEulerOrderNumSeries lam b := rfl

/-- Formal exponential generating series
$\sum_{n=0}^{\infty} \frac{T_{n,\lambda}^{(a,b)}(x)}{n!} X^n
= \left(\frac{X}{e_\lambda(X) - 1}\right)^a \left(\frac{2}{e_\lambda(X) + 1}\right)^b
e_\lambda^x(X) \in R\llbracket X \rrbracket$ of the degenerate Sheffer-type polynomials
(Eq. (18)). -/
noncomputable def degenerateShefferTypeSeries (lam a b x : R) : R⟦X⟧ :=
  degenerateShefferTypeNumSeries lam a b * degExp lam x

/-- Definitional formula for `degenerateShefferTypeSeries`. -/
theorem degenerateShefferTypeSeries_def (lam a b x : R) :
    degenerateShefferTypeSeries lam a b x =
      degenerateShefferTypeNumSeries lam a b * degExp lam x := rfl

@[simp]
theorem constantCoeff_degenerateShefferTypeNumSeries (lam a b : R) :
    constantCoeff (degenerateShefferTypeNumSeries lam a b) = 1 := by
  rw [degenerateShefferTypeNumSeries_def, map_mul,
    constantCoeff_degenerateBernoulliOrderNumSeries,
    constantCoeff_degenerateEulerOrderNumSeries, mul_one]

@[simp]
theorem constantCoeff_degenerateShefferTypeSeries (lam a b x : R) :
    constantCoeff (degenerateShefferTypeSeries lam a b x) = 1 := by
  rw [degenerateShefferTypeSeries_def, map_mul,
    constantCoeff_degenerateShefferTypeNumSeries, constantCoeff_degExp, mul_one]

theorem degenerateShefferTypeSeries_zero_right (lam a b : R) :
    degenerateShefferTypeSeries lam a b 0 = degenerateShefferTypeNumSeries lam a b := by
  rw [degenerateShefferTypeSeries_def, degExp_zero_right, mul_one]

@[simp]
theorem degenerateShefferTypeNumSeries_zero_left (lam b : R) :
    degenerateShefferTypeNumSeries lam 0 b = degenerateEulerOrderNumSeries lam b := by
  rw [degenerateShefferTypeNumSeries_def, degenerateBernoulliOrderNumSeries_zero, one_mul]

@[simp]
theorem degenerateShefferTypeNumSeries_zero_right (lam a : R) :
    degenerateShefferTypeNumSeries lam a 0 = degenerateBernoulliOrderNumSeries lam a := by
  rw [degenerateShefferTypeNumSeries_def, degenerateEulerOrderNumSeries_zero, mul_one]

@[simp]
theorem degenerateShefferTypeSeries_zero_left (lam b x : R) :
    degenerateShefferTypeSeries lam 0 b x = degenerateEulerOrderSeries lam b x := by
  rw [degenerateShefferTypeSeries_def, degenerateShefferTypeNumSeries_zero_left,
    degenerateEulerOrderSeries_def]

@[simp]
theorem degenerateShefferTypeSeries_zero_mid (lam a x : R) :
    degenerateShefferTypeSeries lam a 0 x = degenerateBernoulliOrderSeries lam a x := by
  rw [degenerateShefferTypeSeries_def, degenerateShefferTypeNumSeries_zero_right,
    degenerateBernoulliOrderSeries_def]

theorem degenerateShefferTypeSeries_eq_mul_eulerOrderSeries (lam a b x y : R) :
    degenerateShefferTypeSeries lam a b (x + y) =
      degenerateBernoulliOrderSeries lam a x * degenerateEulerOrderSeries lam b y := by
  rw [degenerateShefferTypeSeries_def, degenerateShefferTypeNumSeries_def,
    degenerateBernoulliOrderSeries_def, degenerateEulerOrderSeries_def, degExp_add]
  ring

theorem degenerateShefferTypeNumSeries_add (lam a₁ a₂ b₁ b₂ : R) :
    degenerateShefferTypeNumSeries lam (a₁ + a₂) (b₁ + b₂) =
      degenerateShefferTypeNumSeries lam a₁ b₁ * degenerateShefferTypeNumSeries lam a₂ b₂ := by
  rw [degenerateShefferTypeNumSeries_def, degenerateShefferTypeNumSeries_def,
    degenerateShefferTypeNumSeries_def, degenerateBernoulliOrderNumSeries_add,
    degenerateEulerOrderNumSeries_add]
  ring

theorem degenerateShefferTypeSeries_add (lam a₁ a₂ b₁ b₂ x y : R) :
    degenerateShefferTypeSeries lam (a₁ + a₂) (b₁ + b₂) (x + y) =
      degenerateShefferTypeSeries lam a₁ b₁ x * degenerateShefferTypeSeries lam a₂ b₂ y := by
  rw [degenerateShefferTypeSeries_def, degenerateShefferTypeSeries_def,
    degenerateShefferTypeSeries_def, degenerateShefferTypeNumSeries_add, degExp_add]
  ring

theorem degenerateShefferTypeSeries_sub_add_one (lam a b x : R) :
    degenerateShefferTypeSeries lam a b (x + 1) - degenerateShefferTypeSeries lam a b x =
      PowerSeries.X * degenerateShefferTypeSeries lam (a - 1) b x := by
  have h1 : degExpShift lam * degenerateBernoulliOrderNumSeries lam a =
      degenerateBernoulliOrderNumSeries lam (a - 1) := by
    rw [← degenerateBernoulliOrderNumSeries_neg_one, ← degenerateBernoulliOrderNumSeries_add]
    congr 1; ring
  calc
    degenerateShefferTypeSeries lam a b (x + 1) - degenerateShefferTypeSeries lam a b x
        = degenerateShefferTypeNumSeries lam a b * (degExp lam x * (degExp lam 1 - 1)) := by
          rw [degenerateShefferTypeSeries_def, degenerateShefferTypeSeries_def, degExp_add]
          ring
    _ = degenerateShefferTypeNumSeries lam a b * degExp lam x *
          (PowerSeries.X * degExpShift lam) := by
          rw [X_mul_degExpShift]; ring
    _ = PowerSeries.X *
          (((degExpShift lam * degenerateBernoulliOrderNumSeries lam a) *
            degenerateEulerOrderNumSeries lam b) * degExp lam x) := by
          rw [degenerateShefferTypeNumSeries_def]; ring
    _ = PowerSeries.X * degenerateShefferTypeSeries lam (a - 1) b x := by
          rw [h1, ← degenerateShefferTypeNumSeries_def, degenerateShefferTypeSeries_def]

theorem degenerateShefferTypeSeries_add_one_add (lam a b x : R) :
    degenerateShefferTypeSeries lam a b (x + 1) + degenerateShefferTypeSeries lam a b x =
      2 * degenerateShefferTypeSeries lam a (b - 1) x := by
  have h1 : degExpHalfShift lam * degenerateEulerOrderNumSeries lam b =
      degenerateEulerOrderNumSeries lam (b - 1) := by
    rw [← degenerateEulerOrderNumSeries_neg_one, ← degenerateEulerOrderNumSeries_add]
    congr 1; ring
  calc
    degenerateShefferTypeSeries lam a b (x + 1) + degenerateShefferTypeSeries lam a b x
        = degenerateShefferTypeNumSeries lam a b * degExp lam x * (degExp lam 1 + 1) := by
          rw [degenerateShefferTypeSeries_def, degenerateShefferTypeSeries_def, degExp_add]
          ring
    _ = degenerateShefferTypeNumSeries lam a b * degExp lam x * (2 * degExpHalfShift lam) := by
          rw [two_mul_degExpHalfShift]
    _ = 2 * ((degenerateBernoulliOrderNumSeries lam a *
          (degExpHalfShift lam * degenerateEulerOrderNumSeries lam b)) * degExp lam x) := by
          rw [degenerateShefferTypeNumSeries_def]; ring
    _ = 2 * degenerateShefferTypeSeries lam a (b - 1) x := by
          rw [h1, ← degenerateShefferTypeNumSeries_def, degenerateShefferTypeSeries_def]

/-- Scaling identity relating $2^n \beta_{n, \lambda/2}(x/2)$ to
`degenerateShefferTypeSeries lam 1 1 x` (used in Theorem 2.7, Eq. (21)). -/
theorem rescale_two_degenerateBernoulliSeries_half (lam x : R) :
    rescale (2 : R)
        (degenerateBernoulliSeries (algebraMap ℚ R (1 / 2) * lam)
          (algebraMap ℚ R (1 / 2) * x)) =
      degenerateShefferTypeSeries lam 1 1 x := by
  have htwo_half : (2 : R) * algebraMap ℚ R (1 / 2) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have hdegExp : ∀ y : R,
      rescale (2 : R) (degExp (algebraMap ℚ R (1 / 2) * lam) (algebraMap ℚ R (1 / 2) * y)) =
        degExp lam y := fun y ↦ by
    ext k
    rw [coeff_rescale, coeff_degExp, coeff_degExp, Algebra.smul_def, Algebra.smul_def,
      ← mul_assoc, mul_comm ((2 : R) ^ k), mul_assoc, pow_mul_degenerateDescFactorial,
      ← mul_assoc 2, ← mul_assoc 2, htwo_half, one_mul, one_mul]
  have hdegExp1 : rescale (2 : R) (degExp (algebraMap ℚ R (1 / 2) * lam) 1) = degExp lam 2 := by
    have h1 : (1 : R) = algebraMap ℚ R (1 / 2) * 2 := by rw [mul_comm, htwo_half]
    calc
      rescale (2 : R) (degExp (algebraMap ℚ R (1 / 2) * lam) 1)
          = rescale (2 : R)
              (degExp (algebraMap ℚ R (1 / 2) * lam) (algebraMap ℚ R (1 / 2) * 2)) := by
            rw [← h1]
      _ = degExp lam 2 := hdegExp 2
  have hdegExp2 : degExp lam 2 = degExp lam 1 * degExp lam 1 := by
    rw [show (2 : R) = 1 + 1 by norm_num, degExp_add]
  have hhalf_num :
      rescale (2 : R) (degenerateBernoulliNumberSeries (algebraMap ℚ R (1 / 2) * lam)) =
        degenerateBernoulliNumberSeries lam * degenerateEulerNumberSeries lam := by
    have h1 := congr_arg (rescale (2 : R))
      (degenerateBernoulliNumberSeries_mul_degExp_sub_one (algebraMap ℚ R (1 / 2) * lam))
    rw [map_mul, map_sub, map_one, rescale_X, hdegExp1, hdegExp2] at h1
    have hfac : degExp lam 1 * degExp lam 1 - 1 =
        (2 : R⟦X⟧) * PowerSeries.X * (degExpShift lam * degExpHalfShift lam) := by
      have hsq : degExp lam 1 * degExp lam 1 - 1 = (degExp lam 1 - 1) * (degExp lam 1 + 1) := by
        ring
      rw [hsq, ← X_mul_degExpShift, ← two_mul_degExpHalfShift]; ring
    rw [hfac] at h1
    have h2X : (2 : R⟦X⟧) * PowerSeries.X *
        (rescale (2 : R) (degenerateBernoulliNumberSeries (algebraMap ℚ R (1 / 2) * lam)) *
          (degExpShift lam * degExpHalfShift lam)) = (2 : R⟦X⟧) * PowerSeries.X * 1 := by
      calc
        (2 : R⟦X⟧) * PowerSeries.X *
            (rescale (2 : R) (degenerateBernoulliNumberSeries (algebraMap ℚ R (1 / 2) * lam)) *
              (degExpShift lam * degExpHalfShift lam))
            = rescale (2 : R) (degenerateBernoulliNumberSeries (algebraMap ℚ R (1 / 2) * lam)) *
                ((2 : R⟦X⟧) * PowerSeries.X * (degExpShift lam * degExpHalfShift lam)) := by ring
        _ = (2 : R⟦X⟧) * PowerSeries.X * 1 := by rw [h1, map_ofNat, mul_one]
    have hinv_prod :
        rescale (2 : R) (degenerateBernoulliNumberSeries (algebraMap ℚ R (1 / 2) * lam)) *
          (degExpShift lam * degExpHalfShift lam) = 1 := by
      ext k
      have hc := congr_arg (PowerSeries.coeff (k + 1)) h2X
      rw [mul_assoc, mul_assoc, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul] at hc
      calc
        PowerSeries.coeff k
            (rescale (2 : R) (degenerateBernoulliNumberSeries (algebraMap ℚ R (1 / 2) * lam)) *
              (degExpShift lam * degExpHalfShift lam))
            = (algebraMap ℚ R (1 / 2) * 2) *
                PowerSeries.coeff k
                  (rescale (2 : R)
                      (degenerateBernoulliNumberSeries (algebraMap ℚ R (1 / 2) * lam)) *
                    (degExpShift lam * degExpHalfShift lam)) := by
              rw [mul_comm (algebraMap ℚ R (1 / 2)) 2, htwo_half, one_mul]
        _ = algebraMap ℚ R (1 / 2) *
              (2 * PowerSeries.coeff k
                (rescale (2 : R)
                    (degenerateBernoulliNumberSeries (algebraMap ℚ R (1 / 2) * lam)) *
                  (degExpShift lam * degExpHalfShift lam))) := by ring
        _ = algebraMap ℚ R (1 / 2) * (2 * PowerSeries.coeff k (1 : R⟦X⟧)) := by rw [hc]
        _ = (algebraMap ℚ R (1 / 2) * 2) * PowerSeries.coeff k (1 : R⟦X⟧) := by ring
        _ = PowerSeries.coeff k (1 : R⟦X⟧) := by
              rw [mul_comm (algebraMap ℚ R (1 / 2)) 2, htwo_half, one_mul]
    calc
      rescale (2 : R) (degenerateBernoulliNumberSeries (algebraMap ℚ R (1 / 2) * lam))
          = (rescale (2 : R) (degenerateBernoulliNumberSeries (algebraMap ℚ R (1 / 2) * lam)) *
              (degExpShift lam * degExpHalfShift lam)) *
              (degenerateBernoulliNumberSeries lam * degenerateEulerNumberSeries lam) := by
            have hcancel :
                (degExpShift lam * degExpHalfShift lam) *
                  (degenerateBernoulliNumberSeries lam * degenerateEulerNumberSeries lam) = 1 := by
              calc
                (degExpShift lam * degExpHalfShift lam) *
                    (degenerateBernoulliNumberSeries lam * degenerateEulerNumberSeries lam)
                    = (degExpShift lam * degenerateBernoulliNumberSeries lam) *
                        (degExpHalfShift lam * degenerateEulerNumberSeries lam) := by ring
                _ = 1 * 1 := by
                      rw [mul_comm (degExpShift lam),
                        degenerateBernoulliNumberSeries_mul_degExpShift,
                        mul_comm (degExpHalfShift lam),
                        degenerateEulerNumberSeries_mul_degExpHalfShift]
                _ = 1 := mul_one 1
            rw [mul_assoc, hcancel, mul_one]
      _ = degenerateBernoulliNumberSeries lam * degenerateEulerNumberSeries lam := by
            rw [hinv_prod, one_mul]
  rw [degenerateBernoulliSeries_def, map_mul, hhalf_num, hdegExp x,
    degenerateShefferTypeSeries_def, degenerateShefferTypeNumSeries_def,
    degenerateBernoulliOrderNumSeries_one, degenerateEulerOrderNumSeries_one]

end DegenerateShefferTypeSeries


/-! ### Degenerate Sheffer-type polynomials and numbers -/


section DegenerateShefferTypeAPI

variable {R : Type*} [CommRing R] [Algebra ℚ R] [BinomialRing R]

/-- Degenerate Sheffer-type polynomial $T_{n,\lambda}^{(a,b)}(x)$ of order $(a, b) \in R^2$
(Eq. (18)). -/
noncomputable def degenerateShefferType (lam a b x : R) (n : ℕ) : R :=
  algebraMap ℚ R (n.factorial : ℚ) *
    PowerSeries.coeff n (degenerateShefferTypeSeries lam a b x)

/-- Definitional formula for `degenerateShefferType`. -/
theorem degenerateShefferType_def (lam a b x : R) (n : ℕ) :
    degenerateShefferType lam a b x n =
      algebraMap ℚ R (n.factorial : ℚ) *
        PowerSeries.coeff n (degenerateShefferTypeSeries lam a b x) := rfl

/-- Degenerate Sheffer-type number $T_{n,\lambda}^{(a,b)}(0)$. -/
noncomputable def degenerateShefferTypeNum (lam a b : R) (n : ℕ) : R :=
  degenerateShefferType lam a b 0 n

/-- Definitional formula for `degenerateShefferTypeNum`. -/
theorem degenerateShefferTypeNum_def (lam a b : R) (n : ℕ) :
    degenerateShefferTypeNum lam a b n = degenerateShefferType lam a b 0 n := rfl

/-- Classical Sheffer-type polynomial $T_{n,0}^{(a,b)}(x)$ at $\lambda = 0$. -/
noncomputable def shefferTypePoly (a b x : R) (n : ℕ) : R :=
  degenerateShefferType 0 a b x n

/-- Definitional formula for `shefferTypePoly`. -/
theorem shefferTypePoly_def (a b x : R) (n : ℕ) :
    shefferTypePoly a b x n = degenerateShefferType 0 a b x n := rfl

@[simp, grind =]
theorem coeff_degenerateShefferTypeSeries (lam a b x : R) (n : ℕ) :
    PowerSeries.coeff n (degenerateShefferTypeSeries lam a b x) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * degenerateShefferType lam a b x n := by
  rw [degenerateShefferType_def, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

@[simp, grind =]
theorem degenerateShefferType_zero (lam a b x : R) :
    degenerateShefferType lam a b x 0 = 1 := by
  rw [degenerateShefferType_def, PowerSeries.coeff_zero_eq_constantCoeff,
    constantCoeff_degenerateShefferTypeSeries]
  simp

@[simp, grind =]
theorem degenerateShefferType_zero_left (lam b x : R) (n : ℕ) :
    degenerateShefferType lam 0 b x n = degenerateEulerOrder lam b x n := by
  rw [degenerateShefferType_def, degenerateShefferTypeSeries_zero_left,
    ← degenerateEulerOrder_def]

@[simp, grind =]
theorem degenerateShefferType_zero_mid (lam a x : R) (n : ℕ) :
    degenerateShefferType lam a 0 x n = degenerateBernoulliOrder lam a x n := by
  rw [degenerateShefferType_def, degenerateShefferTypeSeries_zero_mid,
    ← degenerateBernoulliOrder_def]

theorem degenerateShefferType_zero_zero (lam x : R) (n : ℕ) :
    degenerateShefferType lam 0 0 x n = degenerateDescFactorial lam x n := by
  simp

/-- **Proposition 2.5 (part 1)**: Convolution decomposition of degenerate Sheffer-type polynomials
into higher-order degenerate Bernoulli and Euler polynomials:
$T_{n,\lambda}^{(a,b)}(x + y) = \sum_{k=0}^n \binom{n}{k} \beta_{k,\lambda}^{(a)}(x)
\mathcal{E}_{n-k,\lambda}^{(b)}(y)$. -/
theorem degenerateShefferType_add (lam a b x y : R) (n : ℕ) :
    degenerateShefferType lam a b (x + y) n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateBernoulliOrder lam a x k *
          degenerateEulerOrder lam b y (n - k) := by
  rw [degenerateShefferType_def, degenerateShefferTypeSeries_eq_mul_eulerOrderSeries,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_degenerateBernoulliOrderSeries, coeff_degenerateEulerOrderSeries]
  have hfac := ratCast_mul_factorial_inv_eq'' (R := R) hkn
  linear_combination
    degenerateBernoulliOrder lam a x k *
      degenerateEulerOrder lam b y (n - k) * hfac

/-- **Proposition 2.5 (part 2)**: Appell expansion of degenerate Sheffer-type polynomials:
$T_{n,\lambda}^{(a,b)}(x) = \sum_{k=0}^n \binom{n}{k} T_{k,\lambda}^{(a,b)}(0)
(x)_{n-k,\lambda}$. -/
theorem degenerateShefferType_eq_sum_choose (lam a b x : R) (n : ℕ) :
    degenerateShefferType lam a b x n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateShefferTypeNum lam a b k *
          degenerateDescFactorial lam x (n - k) := by
  rw [degenerateShefferType_def, degenerateShefferTypeSeries_def,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← degenerateShefferTypeSeries_zero_right, coeff_degenerateShefferTypeSeries,
    ← degenerateShefferTypeNum_def, PowerSeries.coeff_degExp, Algebra.smul_def]
  have hfac := ratCast_mul_factorial_inv_eq'' (R := R) hkn
  linear_combination
    degenerateShefferTypeNum lam a b k * degenerateDescFactorial lam x (n - k) * hfac

/-- **Theorem 2.6 (part 1)**: Expansion of $T_{n,\lambda}^{(a,b)}(x)$ in first-order degenerate
Bernoulli polynomials (Eq. (19)):
$T_{n,\lambda}^{(a,b)}(x) = \sum_{k=0}^n \binom{n}{k} T_{k,\lambda}^{(a-1,b)}(0)
\beta_{n-k,\lambda}(x)$. -/
theorem degenerateShefferType_eq_sum_choose_degenerateBernoulli (lam a b x : R) (n : ℕ) :
    degenerateShefferType lam a b x n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateShefferTypeNum lam (a - 1) b k *
          degenerateBernoulli lam x (n - k) := by
  have hps : degenerateShefferTypeSeries lam a b x =
      degenerateShefferTypeNumSeries lam (a - 1) b *
        PowerSeries.degenerateBernoulliSeries lam x := by
    have hsplit : a = (a - 1) + 1 := by ring
    calc
      degenerateShefferTypeSeries lam a b x
          = degenerateShefferTypeSeries lam ((a - 1) + 1) (b + 0) (0 + x) := by
            rw [← hsplit, add_zero, zero_add]
      _ = degenerateShefferTypeSeries lam (a - 1) b 0 *
            degenerateShefferTypeSeries lam 1 0 x :=
            degenerateShefferTypeSeries_add lam (a - 1) 1 b 0 0 x
      _ = degenerateShefferTypeNumSeries lam (a - 1) b *
            PowerSeries.degenerateBernoulliSeries lam x := by
            rw [degenerateShefferTypeSeries_zero_right,
              degenerateShefferTypeSeries_zero_mid,
              degenerateBernoulliOrderSeries_one]
  rw [degenerateShefferType_def, hps, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← degenerateShefferTypeSeries_zero_right,
    coeff_degenerateShefferTypeSeries,
    ← degenerateShefferTypeNum_def, PowerSeries.coeff_degenerateBernoulliSeries]
  have hfac := ratCast_mul_factorial_inv_eq'' (R := R) hkn
  linear_combination
    degenerateShefferTypeNum lam (a - 1) b k * degenerateBernoulli lam x (n - k) * hfac

/-- **Theorem 2.6 (part 2)**: Expansion of $T_{n,\lambda}^{(a,b)}(x)$ in first-order degenerate
Euler polynomials (Eq. (20)):
$T_{n,\lambda}^{(a,b)}(x) = \sum_{k=0}^n \binom{n}{k} T_{k,\lambda}^{(a,b-1)}(0)
\mathcal{E}_{n-k,\lambda}(x)$. -/
theorem degenerateShefferType_eq_sum_choose_degenerateEuler (lam a b x : R) (n : ℕ) :
    degenerateShefferType lam a b x n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateShefferTypeNum lam a (b - 1) k *
          degenerateEuler lam x (n - k) := by
  have hps : degenerateShefferTypeSeries lam a b x =
      degenerateShefferTypeNumSeries lam a (b - 1) *
        degenerateEulerSeries lam x := by
    have hsplit : b = (b - 1) + 1 := by ring
    calc
      degenerateShefferTypeSeries lam a b x
          = degenerateShefferTypeSeries lam (a + 0) ((b - 1) + 1) (0 + x) := by
            rw [add_zero, ← hsplit, zero_add]
      _ = degenerateShefferTypeSeries lam a (b - 1) 0 *
            degenerateShefferTypeSeries lam 0 1 x :=
            degenerateShefferTypeSeries_add lam a 0 (b - 1) 1 0 x
      _ = degenerateShefferTypeNumSeries lam a (b - 1) *
            degenerateEulerSeries lam x := by
            rw [degenerateShefferTypeSeries_zero_right,
              degenerateShefferTypeSeries_zero_left,
              degenerateEulerOrderSeries_one]
  rw [degenerateShefferType_def, hps, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← degenerateShefferTypeSeries_zero_right,
    coeff_degenerateShefferTypeSeries,
    ← degenerateShefferTypeNum_def, coeff_degenerateEulerSeries]
  have hfac := ratCast_mul_factorial_inv_eq'' (R := R) hkn
  linear_combination
    degenerateShefferTypeNum lam a (b - 1) k * degenerateEuler lam x (n - k) * hfac

/-- **Theorem 2.7**: Half-parameter identity (Eq. (21)):
$2^n \beta_{n,\lambda/2}\left(\frac{x}{2}\right) =
\sum_{k=0}^n \binom{n}{k} \beta_{k,\lambda} \mathcal{E}_{n-k,\lambda}(x)$. -/
theorem two_pow_mul_degenerateBernoulli_half (lam x : R) (n : ℕ) :
    (2 : R) ^ n *
        degenerateBernoulli (algebraMap ℚ R (1 / 2) * lam)
          (algebraMap ℚ R (1 / 2) * x) n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateBernoulliNum lam k *
          degenerateEuler lam x (n - k) := by
  have hlhs :
      (2 : R) ^ n *
          degenerateBernoulli (algebraMap ℚ R (1 / 2) * lam)
            (algebraMap ℚ R (1 / 2) * x) n =
        degenerateShefferType lam 1 1 x n := by
    have hc := congr_arg (fun F ↦ algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n F)
      (rescale_two_degenerateBernoulliSeries_half lam x)
    rw [PowerSeries.coeff_rescale, ← degenerateShefferType_def] at hc
    rw [degenerateBernoulli_def]
    calc
      (2 : R) ^ n *
          (algebraMap ℚ R (n.factorial : ℚ) *
            PowerSeries.coeff n
              (PowerSeries.degenerateBernoulliSeries (algebraMap ℚ R (1 / 2) * lam)
                (algebraMap ℚ R (1 / 2) * x)))
          = algebraMap ℚ R (n.factorial : ℚ) *
              ((2 : R) ^ n *
                PowerSeries.coeff n
                  (PowerSeries.degenerateBernoulliSeries (algebraMap ℚ R (1 / 2) * lam)
                    (algebraMap ℚ R (1 / 2) * x))) := by ring
      _ = degenerateShefferType lam 1 1 x n := hc
  have hrhs :
      degenerateShefferType lam 1 1 x n =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * degenerateBernoulliNum lam k *
            degenerateEuler lam x (n - k) := by
    simpa [zero_add, degenerateBernoulliOrder_one_order,
      degenerateBernoulliNum_def, degenerateEulerOrder_one_order] using
      degenerateShefferType_add lam 1 1 0 x n
  rw [hlhs, hrhs]

/-- **Theorem 2.8**: Forward difference identity for degenerate Sheffer-type polynomials
(Eq. (23)):
$T_{n,\lambda}^{(a,b)}(x + 1) - T_{n,\lambda}^{(a,b)}(x) = n\, T_{n-1,\lambda}^{(a-1,b)}(x)$. -/
theorem degenerateShefferType_add_one_sub (lam a b x : R) (n : ℕ) :
    degenerateShefferType lam a b (x + 1) n - degenerateShefferType lam a b x n =
      (n : R) * degenerateShefferType lam (a - 1) b x (n - 1) := by
  have hps := congr_arg (fun F ↦ algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n F)
    (degenerateShefferTypeSeries_sub_add_one lam a b x)
  rw [map_sub, mul_sub, ← degenerateShefferType_def, ← degenerateShefferType_def] at hps
  cases n with
  | zero => simp at hps ⊢
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_degenerateShefferTypeSeries] at hps
    have hrat : (algebraMap ℚ R ((m + 1).factorial : ℚ)) * algebraMap ℚ R (m.factorial : ℚ)⁻¹ =
        ((m + 1 : ℕ) : R) := by
      rw [← map_mul, Nat.factorial_succ, Nat.cast_mul, mul_inv_cancel_right₀
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), map_natCast]
    calc
      degenerateShefferType lam a b (x + 1) (m + 1) -
          degenerateShefferType lam a b x (m + 1)
          = (algebraMap ℚ R ((m + 1).factorial : ℚ) * algebraMap ℚ R (m.factorial : ℚ)⁻¹) *
              degenerateShefferType lam (a - 1) b x m := by rw [hps]; ring
      _ = ((m + 1 : ℕ) : R) * degenerateShefferType lam (a - 1) b x ((m + 1) - 1) := by
          rw [hrat, Nat.add_sub_cancel]

/-- Forward sum identity for degenerate Sheffer-type polynomials:
$T_{n,\lambda}^{(a,b)}(x + 1) + T_{n,\lambda}^{(a,b)}(x) = 2\, T_{n,\lambda}^{(a,b-1)}(x)$. -/
theorem degenerateShefferType_add_one_add (lam a b x : R) (n : ℕ) :
    degenerateShefferType lam a b (x + 1) n + degenerateShefferType lam a b x n =
      2 * degenerateShefferType lam a (b - 1) x n := by
  have hps := congr_arg (fun F ↦ algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n F)
    (degenerateShefferTypeSeries_add_one_add lam a b x)
  rw [map_add, mul_add, ← degenerateShefferType_def, ← degenerateShefferType_def,
    PowerSeries.coeff_ofNat_mul, coeff_degenerateShefferTypeSeries] at hps
  have hinv : algebraMap ℚ R (n.factorial : ℚ) * algebraMap ℚ R (n.factorial : ℚ)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
  linear_combination hps + 2 * degenerateShefferType lam a (b - 1) x n * hinv

end DegenerateShefferTypeAPI


/-! ### RingHom preservation, real continuity, limits, and real-analytic generating function -/

section DegenerateShefferTypeMaps

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [BinomialRing R]
  [CommRing S] [Algebra ℚ S] [BinomialRing S]

/-- Ring homomorphisms preserve `degenerateShefferTypeNumSeries`. -/
@[simp]
theorem map_degenerateShefferTypeNumSeries (f : R →+* S) (lam a b : R) :
    PowerSeries.map f (degenerateShefferTypeNumSeries lam a b) =
      degenerateShefferTypeNumSeries (f lam) (f a) (f b) := by
  rw [degenerateShefferTypeNumSeries_def,
    degenerateShefferTypeNumSeries_def, map_mul,
    map_degenerateBernoulliOrderNumSeries,
    map_degenerateEulerOrderNumSeries]

/-- Ring homomorphisms preserve `degenerateShefferTypeSeries`. -/
@[simp]
theorem map_degenerateShefferTypeSeries (f : R →+* S) (lam a b x : R) :
    PowerSeries.map f (degenerateShefferTypeSeries lam a b x) =
      degenerateShefferTypeSeries (f lam) (f a) (f b) (f x) := by
  rw [degenerateShefferTypeSeries_def, degenerateShefferTypeSeries_def,
    map_mul, map_degenerateShefferTypeNumSeries, PowerSeries.map_degExp]

/-- Ring homomorphisms preserve `degenerateShefferType`. -/
theorem map_degenerateShefferType (f : R →+* S) (lam a b x : R) (n : ℕ) :
    f (degenerateShefferType lam a b x n) =
      degenerateShefferType (f lam) (f a) (f b) (f x) n := by
  rw [degenerateShefferType_def, degenerateShefferType_def, map_mul,
    RingHom.map_rat_algebraMap, ← PowerSeries.coeff_map,
    map_degenerateShefferTypeSeries]

/-- Ring homomorphisms preserve `degenerateShefferTypeNum`. -/
theorem map_degenerateShefferTypeNum (f : R →+* S) (lam a b : R) (n : ℕ) :
    f (degenerateShefferTypeNum lam a b n) =
      degenerateShefferTypeNum (f lam) (f a) (f b) n := by
  rw [degenerateShefferTypeNum_def, degenerateShefferTypeNum_def,
    map_degenerateShefferType f, map_zero]

end DegenerateShefferTypeMaps


open scoped NNReal ENNReal

private lemma continuous_sum_range_sheffer {n : ℕ} (f : ℕ → ℝ → ℝ)
    (hf : ∀ k < n, Continuous (f k)) :
    Continuous (fun t : ℝ ↦ ∑ k ∈ Finset.range n, f k t) := by
  induction n with
  | zero => simp [continuous_const]
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)).add (hf n (Nat.lt_succ_self n))

/-- For fixed $a, b, x \in \mathbb{R}$ and $n \in \mathbb{N}$, the map
$\lambda \mapsto T_{n,\lambda}^{(a,b)}(x)$ is continuous on $\mathbb{R}$. -/
theorem continuous_degenerateShefferType (a b x : ℝ) (n : ℕ) :
    Continuous (fun lam : ℝ ↦ degenerateShefferType lam a b x n) := by
  have heq : (fun lam : ℝ ↦ degenerateShefferType lam a b x n) =
      fun lam : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * degenerateBernoulliOrder lam a x k *
          degenerateEulerOrder lam b 0 (n - k) := by
    ext lam
    simpa [add_zero] using degenerateShefferType_add lam a b x 0 n
  rw [heq]
  refine continuous_sum_range_sheffer _ fun k _ ↦ ?_
  exact (continuous_const.mul (continuous_degenerateBernoulliOrder a x k)).mul
    (continuous_degenerateEulerOrder b 0 (n - k))

/-- Classical limit $\lim_{\lambda \to 0} T_{n,\lambda}^{(a,b)}(x) = T_{n,0}^{(a,b)}(x)$ for all
$a, b, x \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem tendsto_degenerateShefferType_zero (a b x : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degenerateShefferType lam a b x n) (𝓝 0)
      (𝓝 (shefferTypePoly a b x n)) := by
  simpa [shefferTypePoly_def] using (continuous_degenerateShefferType a b x n).tendsto 0

/-- The real exponential generating function for degenerate Sheffer-type polynomials
(Eq. (18)):
$\left(\frac{t}{e_\lambda(t) - 1}\right)^a \left(\frac{2}{e_\lambda(t) + 1}\right)^b e_\lambda^x(t)$
for $t \neq 0$, extended continuously at $t = 0$. -/
noncomputable def degenerateShefferTypeGenFun (lam a b x t : ℝ) : ℝ :=
  (dslope (Real.degenerateExp lam 1) 0 t) ^ (-a) *
    ((Real.degenerateExp lam 1 t + 1) / 2) ^ (-b) *
    Real.degenerateExp lam x t

/-- Definitional formula for `degenerateShefferTypeGenFun`. -/
theorem degenerateShefferTypeGenFun_def (lam a b x t : ℝ) :
    degenerateShefferTypeGenFun lam a b x t =
      (dslope (Real.degenerateExp lam 1) 0 t) ^ (-a) *
        ((Real.degenerateExp lam 1 t + 1) / 2) ^ (-b) *
        Real.degenerateExp lam x t := rfl

/-- Away from $t = 0$, on $0 < (e_\lambda(t) - 1) / t$ and $0 < e_\lambda(t) + 1$,
`degenerateShefferTypeGenFun` equals
$\left(\frac{t}{e_\lambda(t) - 1}\right)^a \left(\frac{2}{e_\lambda(t) + 1}\right)^b
e_\lambda^x(t)$. -/
theorem degenerateShefferTypeGenFun_of_ne_zero (lam a b x : ℝ) {t : ℝ} (ht : t ≠ 0)
    (hpos1 : 0 < (Real.degenerateExp lam 1 t - 1) / t)
    (hpos2 : 0 < Real.degenerateExp lam 1 t + 1) :
    degenerateShefferTypeGenFun lam a b x t =
      (t / (Real.degenerateExp lam 1 t - 1)) ^ a *
        (2 / (Real.degenerateExp lam 1 t + 1)) ^ b *
        Real.degenerateExp lam x t := by
  have hd : dslope (Real.degenerateExp lam 1) 0 t = (Real.degenerateExp lam 1 t - 1) / t := by
    rw [dslope_of_ne _ ht, slope_def_field, sub_zero, Real.degenerateExp_zero_arg]
  have h2 : 0 ≤ (Real.degenerateExp lam 1 t + 1) / 2 := by positivity
  rw [degenerateShefferTypeGenFun_def, hd, Real.rpow_neg hpos1.le, ← Real.inv_rpow hpos1.le,
    inv_div, Real.rpow_neg h2, ← Real.inv_rpow h2, inv_div]

/-- Real analyticity of `degenerateShefferTypeGenFun` at $t = 0$. -/
theorem analyticAt_degenerateShefferTypeGenFun_zero (lam a b x : ℝ) :
    AnalyticAt ℝ (degenerateShefferTypeGenFun lam a b x) 0 := by
  have heq : degenerateShefferTypeGenFun lam a b x =
      fun t ↦ degenerateBernoulliOrderGenFun lam a 0 t *
        degenerateEulerOrderGenFun lam b x t := by
    ext t
    simp only [degenerateShefferTypeGenFun_def, degenerateBernoulliOrderGenFun_def,
      degenerateEulerOrderGenFun_def, Real.degenerateExp_zero_right, mul_one, mul_assoc]
  rw [heq]
  exact (analyticAt_degenerateBernoulliOrderGenFun_zero lam a 0).mul
    (analyticAt_degenerateEulerOrderGenFun_zero lam b x)

/-- Convergent Taylor expansion of `degenerateShefferTypeGenFun` around $t = 0$
(Eq. (18)): there exists $r > 0$ such that for all $t \neq 0$ with $|t| < r$,
$\sum_{n=0}^\infty T_{n,\lambda}^{(a,b)}(x) \frac{t^n}{n!} =
\left(\frac{t}{e_\lambda(t) - 1}\right)^a \left(\frac{2}{e_\lambda(t) + 1}\right)^b
e_\lambda^x(t)$. -/
theorem eventually_hasSum_degenerateShefferType (lam a b x : ℝ) :
    ∃ r > 0, (∀ t : ℝ, |t| < r →
      HasSum (fun n : ℕ ↦ degenerateShefferType lam a b x n * t ^ n / (n.factorial : ℝ))
        (degenerateShefferTypeGenFun lam a b x t)) ∧
      (∀ t : ℝ, t ≠ 0 → |t| < r →
        HasSum (fun n : ℕ ↦
            degenerateShefferType lam a b x n * t ^ n / (n.factorial : ℝ))
          ((t / (Real.degenerateExp lam 1 t - 1)) ^ a *
            (2 / (Real.degenerateExp lam 1 t + 1)) ^ b *
            Real.degenerateExp lam x t)) := by
  have htsT : TauCeti.taylorSeries (degenerateShefferTypeGenFun lam a b x) 0 =
      degenerateShefferTypeSeries lam a b x := by
    have heq : degenerateShefferTypeGenFun lam a b x =
        degenerateBernoulliOrderGenFun lam a 0 * degenerateEulerOrderGenFun lam b x := by
      ext t
      simp only [Pi.mul_apply, degenerateShefferTypeGenFun_def, degenerateBernoulliOrderGenFun_def,
        degenerateEulerOrderGenFun_def, Real.degenerateExp_zero_right, mul_one, mul_assoc]
    rw [heq, TauCeti.taylorSeries_mul (analyticAt_degenerateBernoulliOrderGenFun_zero lam a 0)
      (analyticAt_degenerateEulerOrderGenFun_zero lam b x),
      taylorSeries_degenerateBernoulliOrderGenFun, taylorSeries_degenerateEulerOrderGenFun,
      degenerateBernoulliOrderSeries_def, degenerateEulerOrderSeries_def,
      degenerateShefferTypeSeries_def, degenerateShefferTypeNumSeries_def,
      PowerSeries.degExp_zero_right, mul_one]
    ring
  obtain ⟨hd_ana, hd0, _⟩ := analyticAt_dslope_degenerateExp_one lam
  have hev_pos1 : ∀ᶠ t in nhds (0 : ℝ), 0 < dslope (Real.degenerateExp lam 1) 0 t :=
    (tendsto_const_nhds (x := (0 : ℝ))).eventually_lt hd_ana.continuousAt
      (by rw [hd0]; exact zero_lt_one)
  have hev_pos2 : ∀ᶠ t in nhds (0 : ℝ), 0 < Real.degenerateExp lam 1 t + 1 :=
    (tendsto_const_nhds (x := (0 : ℝ))).eventually_lt
      ((analyticAt_degenerateExp_zero lam 1).continuousAt.add continuousAt_const) (by norm_num)
  obtain ⟨p, r0, hp⟩ := analyticAt_degenerateShefferTypeGenFun_zero lam a b x
  obtain ⟨ε, hε, hmem⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Metric.eball_mem_nhds (0 : ℝ) hp.r_pos)
      (Filter.inter_mem hev_pos1 hev_pos2))
  refine ⟨ε, hε, fun t ht ↦ ?_, fun t ht0 ht ↦ ?_⟩
  · have ht_ball := hmem (by simpa [Metric.mem_ball, dist_zero_right] using ht :
      t ∈ Metric.ball (0 : ℝ) ε)
    have hs := hp.hasSum ht_ball.1
    rw [zero_add] at hs
    refine hs.congr_fun fun n ↦ ?_
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, ← hp.hasFPowerSeriesAt.coeff_taylorSeries,
      htsT, coeff_degenerateShefferTypeSeries, eq_ratCast]
    push_cast; ring
  · have ht_ball := hmem (by simpa [Metric.mem_ball, dist_zero_right] using ht :
      t ∈ Metric.ball (0 : ℝ) ε)
    have hs := hp.hasSum ht_ball.1
    rw [zero_add] at hs
    have hpos1 : 0 < (Real.degenerateExp lam 1 t - 1) / t := by
      have hds : 0 < dslope (Real.degenerateExp lam 1) 0 t := ht_ball.2.1
      rwa [dslope_of_ne _ ht0, slope_def_field, sub_zero, Real.degenerateExp_zero_arg] at hds
    rw [← degenerateShefferTypeGenFun_of_ne_zero lam a b x ht0 hpos1 ht_ball.2.2]
    refine hs.congr_fun fun n ↦ ?_
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, ← hp.hasFPowerSeriesAt.coeff_taylorSeries,
      htsT, coeff_degenerateShefferTypeSeries, eq_ratCast]
    push_cast; ring



/-- Non-vacuity and separation witness on $\mathbb{Q}$, $\mathbb{Q}\llbracket X \rrbracket$, and
$\mathbb{R}$ for degenerate Sheffer-type polynomials $T_{n,\lambda}^{(a,b)}(x)$ and Theorems
2.6–2.8. -/
theorem exists_degenerateShefferType_witness :
    Nontrivial ℚ ∧ Nontrivial ℝ ∧
      degenerateShefferType (2 : ℚ) 1 1 3 1 = 3 ∧
      degenerateShefferType (0 : ℚ) 1 1 3 1 = 2 ∧
      degenerateShefferTypeNum (2 : ℚ) 1 1 1 = 0 ∧
      degenerateShefferType (2 : ℚ) 1 1 3 1 ≠
        degenerateShefferType (0 : ℚ) 1 1 3 1 ∧
      degenerateShefferTypeSeries (2 : ℚ) 1 1 3 ≠
        degenerateShefferTypeSeries (0 : ℚ) 1 1 3 := by
  have h1 : degenerateShefferType (2 : ℚ) 1 1 3 1 = 3 := by
    rw [← add_zero (3 : ℚ), degenerateShefferType_add (2 : ℚ) 1 1 3 0 1, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, Nat.cast_one,
      one_mul, degenerateBernoulliOrder_zero, degenerateBernoulliOrder_one_order,
      degenerateEulerOrder_zero, degenerateEulerOrder_one_order,
      degenerateEuler_eq_sum_choose, Finset.sum_range_succ,
      degenerateEulerNum_zero, degenerateEulerNum_one,
      degenerateDescFactorial_zero, degenerateDescFactorial_one, degenerateBernoulli_one]
    norm_num
  have h0 : degenerateShefferType (0 : ℚ) 1 1 3 1 = 2 := by
    rw [← add_zero (3 : ℚ), degenerateShefferType_add (0 : ℚ) 1 1 3 0 1, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, Nat.cast_one,
      one_mul, degenerateBernoulliOrder_zero, degenerateBernoulliOrder_one_order,
      degenerateEulerOrder_zero, degenerateEulerOrder_one_order,
      degenerateEuler_eq_sum_choose, Finset.sum_range_succ,
      degenerateEulerNum_zero, degenerateEulerNum_one,
      degenerateDescFactorial_zero, degenerateDescFactorial_one, degenerateBernoulli_one]
    norm_num
  have hnum : degenerateShefferTypeNum (2 : ℚ) 1 1 1 = 0 := by
    rw [degenerateShefferTypeNum_def, ← add_zero (0 : ℚ),
      degenerateShefferType_add (2 : ℚ) 1 1 0 0 1,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, Nat.cast_one,
      one_mul, degenerateBernoulliOrder_zero, degenerateBernoulliOrder_one_order,
      degenerateEulerOrder_zero, degenerateEulerOrder_one_order,
      degenerateEuler_eq_sum_choose, Finset.sum_range_succ,
      degenerateEulerNum_zero, degenerateEulerNum_one,
      degenerateDescFactorial_zero, degenerateDescFactorial_one, degenerateBernoulli_one]
    norm_num
  have hps : degenerateShefferTypeSeries (2 : ℚ) 1 1 3 ≠
      degenerateShefferTypeSeries (0 : ℚ) 1 1 3 := fun h ↦ by
    have hc := congr_arg (PowerSeries.coeff 1) h
    rw [coeff_degenerateShefferTypeSeries, coeff_degenerateShefferTypeSeries, h1, h0] at hc
    norm_num at hc
  refine ⟨inferInstance, inferInstance, h1, h0, hnum, by rw [h1, h0]; norm_num, hps⟩


end

end Papers.arxiv_2507_20167
