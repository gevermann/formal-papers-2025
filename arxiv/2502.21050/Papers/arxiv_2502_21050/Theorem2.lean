module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wang, Yingrui Zhang, "Hankel
   determinants for convolution powers of Motzkin numbers", arXiv:2502.21050,
   https://arxiv.org/abs/2502.21050. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_21050.Theorem1

/-!
# Hankel Determinants for $r = 6$: Theorem 2 (`\label{example-F6}`) and Conjecture 3

This module formalizes Theorem 2 (`\label{example-F6}`, `main.tex:197-213`) and Conjecture 3
(`main.tex:215-222`) of Ying Wang and Yingrui Zhang, *"Hankel determinants for convolution powers
of Motzkin numbers"* (`arXiv:2502.21050v1`):

* Denominator-cleared backward step lemmas `tauPrev_d0_cleared`, `tauPrev_d2_cleared`, and
  `eq_of_mul_eq_of_constantCoeff_ne_zero` for chaining Sulanke–Xin quadratic transformations
  with rational-function coefficients in $p$.
* The $6$-step shifted-periodic $\tau$-chain $F_0 \to F_1^{(1)}$ and
  $F_1^{(p)} \to F_2^{(p)} \to F_3^{(p)} \to F_4^{(p)} \to F_5^{(p)} \to F_6^{(p)} \to F_1^{(p+1)}$
  for $r = 6$, yielding the order-$6$ shift recursion
  $$H_{m+6}(F_1^{(p)}) = -\left(\frac{p+1}{p}\right)^5 H_m(F_1^{(p+1)}).$$
* **Theorem 2** (`\label{example-F6}`, `main.tex:197-213`): closed-form formulas for
  $H_{6n+j}(F(x, 6))$ ($0 \le j \le 5$) for all $n \in \mathbb{N}$.
* **Conjecture 3** (`main.tex:215-222`): both the sign-corrected statement
  `Conjecture3SignCorrected` (with $\alpha_n = (-1)^{n+1} \frac{1}{18} r(r-3)$ satisfying
  $|\alpha_n| = \frac{1}{18} r(r-3)$, proved for $r = 3$ and $r = 6$, including the cancellation
  identity $H_{6n+2}(F(x, 6)) + H_{6n-1}(F(x, 6)) = (-1)^{n+1} \cdot 9 (n+1)^5$ for all $n \ge 1$)
  and the literal constant-$\alpha$ statement `Conjecture3ConstantAlpha` (proved for $r = 3$ and
  refuted for $r = 6$ where the sign alternates between $n = 1$ and $n = 2$).

## Main declarations

* `Papers.«arxiv-2502.21050».tauPrev_d0_cleared`
* `Papers.«arxiv-2502.21050».tauPrev_d2_cleared`
* `Papers.«arxiv-2502.21050».eq_of_mul_eq_of_constantCoeff_ne_zero`
* `Papers.«arxiv-2502.21050».sec2_F6_F1`
* `Papers.«arxiv-2502.21050».sec2_F6_eq_G0`
* `Papers.«arxiv-2502.21050».sec2_F6_recursion`
* `Papers.«arxiv-2502.21050».sec2_F6_shift`
* `Papers.«arxiv-2502.21050».theorem2_rat`
* `Papers.«arxiv-2502.21050».theorem2`
* `Papers.«arxiv-2502.21050».hankelDet_motzkinPowSeries_six_add_two_add_sub_one`
* `Papers.«arxiv-2502.21050».Conjecture3SignCorrected`
* `Papers.«arxiv-2502.21050».conjecture3SignCorrected_three`
* `Papers.«arxiv-2502.21050».conjecture3SignCorrected_six`
* `Papers.«arxiv-2502.21050».Conjecture3ConstantAlpha`
* `Papers.«arxiv-2502.21050».conjecture3ConstantAlpha_three`
* `Papers.«arxiv-2502.21050».not_conjecture3ConstantAlpha_six`
-/

public section

noncomputable section

namespace Papers.arxiv_2502_21050

open Matrix PowerSeries

/-! ### 1. Denominator-cleared backward $\tau$-step helpers -/

/-- Denominator-cleared form of `tauPrev_mul_denom` for a $d = 0$ step with
$u_L(x) = 1 + b x$: multiplying by a scalar $k$ with $k c = kc$ and $k b = kb$ eliminates
divisions from the continuant recurrence $(D_{\mathrm{next}}, N_{\mathrm{next}}) \mapsto (D, N)$. -/
theorem tauPrev_d0_cleared {R : Type*} [CommRing R] (c b k kc kb : R) (G D_next N_next : R⟦X⟧)
    (hkc : k * c = kc) (hkb : k * b = kb) (hG : G * D_next = N_next) :
    tauPrev 0 c (1 + PowerSeries.C b * PowerSeries.X) G *
      ((PowerSeries.C k + PowerSeries.C kb * PowerSeries.X) * D_next -
        PowerSeries.C k * PowerSeries.X ^ 2 * N_next) =
    PowerSeries.C kc * D_next := by
  have h := tauPrev_mul_denom 0 c (uL := 1 + PowerSeries.C b * PowerSeries.X)
    (G := G) (D_next := D_next) (N_next := N_next) (by simp) hG
  have hkc' : PowerSeries.C k * PowerSeries.C c = PowerSeries.C kc := by
    rw [← map_mul, hkc]
  have hkb' : PowerSeries.C k * PowerSeries.C b = PowerSeries.C kb := by
    rw [← map_mul, hkb]
  linear_combination
    PowerSeries.C k * h -
      tauPrev 0 c (1 + PowerSeries.C b * PowerSeries.X) G * PowerSeries.X * D_next * hkb' +
      D_next * hkc'

/-- Denominator-cleared form of `tauPrev_mul_denom` for a $d = 2$ step with cubic
$u_L(x) = 1 + b_1 x + b_2 x^2 + b_3 x^3$ and scalar multiplier $k$ satisfying $k c = kc$. -/
theorem tauPrev_d2_cleared {R : Type*} [CommRing R] (c b1 b2 b3 k kc : R)
    (G D_next N_next : R⟦X⟧) (hkc : k * c = kc) (hG : G * D_next = N_next) :
    tauPrev 2 c
      (1 + PowerSeries.C b1 * PowerSeries.X + PowerSeries.C b2 * PowerSeries.X ^ 2 +
        PowerSeries.C b3 * PowerSeries.X ^ 3) G *
      (PowerSeries.C k *
        (1 + PowerSeries.C b1 * PowerSeries.X + PowerSeries.C b2 * PowerSeries.X ^ 2 +
          PowerSeries.C b3 * PowerSeries.X ^ 3) * D_next -
        PowerSeries.C k * PowerSeries.X ^ 4 * N_next) =
    PowerSeries.C kc * PowerSeries.X ^ 2 * D_next := by
  let uL : R⟦X⟧ :=
    1 + PowerSeries.C b1 * PowerSeries.X + PowerSeries.C b2 * PowerSeries.X ^ 2 +
      PowerSeries.C b3 * PowerSeries.X ^ 3
  have h := tauPrev_mul_denom 2 c (uL := uL) (G := G) (D_next := D_next) (N_next := N_next)
    (by simp [uL]) hG
  have hkc' : PowerSeries.C k * PowerSeries.C c = PowerSeries.C kc := by
    rw [← map_mul, hkc]
  change tauPrev 2 c uL G *
    (PowerSeries.C k * uL * D_next - PowerSeries.C k * PowerSeries.X ^ 4 * N_next) =
    PowerSeries.C kc * PowerSeries.X ^ 2 * D_next
  linear_combination PowerSeries.C k * h + PowerSeries.X ^ 2 * D_next * hkc'

/-- Over $\mathbb{Q}$, if $D \in \mathbb{Q}⟦X⟧$ has nonzero constant term and
$F_1 D = N$ and $F_2 D = N$, then $F_1 = F_2$. -/
theorem eq_of_mul_eq_of_constantCoeff_ne_zero {F₁ F₂ D N : ℚ⟦X⟧}
    (hD : PowerSeries.constantCoeff D ≠ 0) (h₁ : F₁ * D = N) (h₂ : F₂ * D = N) :
    F₁ = F₂ := by
  let c0 := PowerSeries.constantCoeff D
  have hD' : PowerSeries.constantCoeff (PowerSeries.C c0⁻¹ * D) = 1 := by
    simp [c0, inv_mul_cancel₀ hD]
  have h₁' : F₁ * (PowerSeries.C c0⁻¹ * D) = PowerSeries.C c0⁻¹ * N := by
    linear_combination PowerSeries.C c0⁻¹ * h₁
  have h₂' : F₂ * (PowerSeries.C c0⁻¹ * D) = PowerSeries.C c0⁻¹ * N := by
    linear_combination PowerSeries.C c0⁻¹ * h₂
  exact eq_of_mul_eq_of_constantCoeff_eq_one hD' h₁' h₂'

/-! ### 2. The $6$-step shifted-periodic $\tau$-chain for $r = 6$ -/

/-- Auxiliary polynomial factor $A_1(p) = (4p + 1)(4p - 7)$ in Theorem 2 (`main.tex:200-201`)
under $n = p - 1$. -/
def F6_A1 (p : ℚ) : ℚ := (4 * p + 1) * (4 * p - 7)

/-- Auxiliary quadratic factor $A_2(p) = 144p^2 - 216p - 83$ in Theorem 2 (`main.tex:205`)
under $n = p - 1$. -/
def F6_A2 (p : ℚ) : ℚ := 144 * p ^ 2 - 216 * p - 83

/-- Auxiliary quadratic factor $A_3(p) = 144p^2 + 504p + 277$ in Theorem 2 (`main.tex:208`)
under $n = p - 1$. -/
def F6_A3 (p : ℚ) : ℚ := 144 * p ^ 2 + 504 * p + 277

/-- Auxiliary polynomial factor $A_4(p) = (4p + 11)(4p + 3)$ in Theorem 2 (`main.tex:210`)
under $n = p - 1$. -/
def F6_A4 (p : ℚ) : ℚ := (4 * p + 11) * (4 * p + 3)

private theorem F6_A_ne_zero {p : ℚ} (k : ℕ) (hp : p = (k : ℚ) + 1) :
    p ≠ 0 ∧ p + 1 ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧
      F6_A1 p ≠ 0 ∧ F6_A2 p ≠ 0 ∧ F6_A3 p ≠ 0 ∧ F6_A4 p ≠ 0 := by
  subst hp
  cases k with
  | zero =>
    dsimp [F6_A1, F6_A2, F6_A3, F6_A4]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num⟩
  | succ m =>
    have hm : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
    dsimp [F6_A1, F6_A2, F6_A3, F6_A4]
    push_cast
    refine ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith

/-- The parameterized series family $F_1^{(p)}(x) \in \mathbb{Q}⟦X⟧$ for $r = 6$:
$$F_1^{(p)}(x) = \frac{(4p+1)(2p+1)(4p-7)(p+1)}{10p} - \frac{2(p+1)(2p+1)}{3p} x
  + \frac{2(p+1)(2p+1)}{p} x^2 - \frac{p+1}{p} x^4 + x^{10} F(x, 6).$$ -/
def sec2_F6_F1 (p : ℚ) : ℚ⟦X⟧ :=
  PowerSeries.C ((p + 1) * (2 * p + 1) * F6_A1 p / (10 * p)) +
    PowerSeries.C (-2 * (p + 1) * (2 * p + 1) / (3 * p)) * PowerSeries.X +
    PowerSeries.C (2 * (p + 1) * (2 * p + 1) / p) * PowerSeries.X ^ 2 +
    PowerSeries.C (-(p + 1) / p) * PowerSeries.X ^ 4 +
    PowerSeries.X ^ 10 * motzkinPowSeries ℚ 6

/-- Initial $\tau$-step $F(x, 6) \xrightarrow{\tau} F_1^{(1)}(x)$ for $r = 6$:
$H_{m+1}(F(x, 6)) = H_m(F_1^{(1)})$ for all $m \in \mathbb{N}$. -/
theorem sec2_F6_eq_G0 (m : ℕ) :
    hankelDet (m + 1) (motzkinPowSeries ℚ 6) = hankelDet m (sec2_F6_F1 1) := by
  let F₀ := motzkinPowSeries ℚ 6
  let uL : ℚ⟦X⟧ := 1 + PowerSeries.C (-6 : ℚ) * PowerSeries.X
  let B : ℚ⟦X⟧ := uL - PowerSeries.X ^ (0 + 2) * sec2_F6_F1 1
  have hBF₀ : B * F₀ = 1 := by
    dsimp [B, uL, sec2_F6_F1, F6_A1, F₀]
    have h := motzkinPowSeries_functional_eq_six ℚ
    have hc0 : PowerSeries.C (((1 : ℚ) + 1) * (2 * 1 + 1) * ((4 * 1 + 1) * (4 * 1 - 7)) /
        (10 * 1)) = -9 := by
      rw [show ((1 : ℚ) + 1) * (2 * 1 + 1) * ((4 * 1 + 1) * (4 * 1 - 7)) / (10 * 1) = -9 by
        norm_num, map_neg, map_ofNat]
    have hc1 : PowerSeries.C (-2 * ((1 : ℚ) + 1) * (2 * 1 + 1) / (3 * 1)) = -4 := by
      rw [show -2 * ((1 : ℚ) + 1) * (2 * 1 + 1) / (3 * 1) = -4 by norm_num, map_neg, map_ofNat]
    have hc2 : PowerSeries.C (2 * ((1 : ℚ) + 1) * (2 * 1 + 1) / (1 : ℚ)) = 12 := by
      rw [show 2 * ((1 : ℚ) + 1) * (2 * 1 + 1) / (1 : ℚ) = 12 by norm_num, map_ofNat]
    have hc4 : PowerSeries.C (-((1 : ℚ) + 1) / 1) = -2 := by
      rw [show -((1 : ℚ) + 1) / (1 : ℚ) = -2 by norm_num, map_neg, map_ofNat]
    rw [hc0, hc1, hc2, hc4]
    simp only [map_neg, map_ofNat]
    linear_combination h
  have hB0 : PowerSeries.constantCoeff B = 1 := by
    dsimp [B, uL]
    simp
  have hF₀0 : PowerSeries.constantCoeff F₀ = 1 := constantCoeff_motzkinPowSeries ℚ 6
  have hstep := hankelDet_tau_step m (1 : ℚ) (F := F₀) (F₀ := F₀) (B := B) (uL := uL)
    (G := sec2_F6_F1 1) (by simp) hBF₀ rfl hB0 hF₀0 (coeff_add_two_one_add_C_mul_X (-6 : ℚ))
  have hm : 0 + 1 + m = m + 1 := by omega
  rw [hm] at hstep
  simpa [F₀] using hstep

private def F6_step6 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (-p * (2 * p + 1) * F6_A4 p / (10 * (p + 1)))
    (1 + PowerSeries.C (-6 : ℚ) * PowerSeries.X) (sec2_F6_F1 (p + 1))

private def F6_step5 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (20 * F6_A3 p / (9 * F6_A4 p ^ 2))
    (1 + PowerSeries.C (20 / (3 * F6_A4 p)) * PowerSeries.X) (F6_step6 p)

private def F6_step4 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (9 * F6_A2 p * F6_A4 p / (2 * (2 * p + 1) * F6_A3 p ^ 2))
    (1 + PowerSeries.C (-40 * (F6_A3 p + 10) / (3 * F6_A3 p * F6_A4 p)) * PowerSeries.X)
    (F6_step5 p)

private def F6_step3 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (-9 * F6_A1 p * F6_A3 p / (2 * (2 * p + 1) * F6_A2 p ^ 2))
    (1 + PowerSeries.C (60 * (F6_A2 p + F6_A3 p) / (F6_A2 p * F6_A3 p)) * PowerSeries.X)
    (F6_step4 p)

private def F6_step2 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (20 * F6_A2 p / (9 * F6_A1 p ^ 2))
    (1 + PowerSeries.C (-40 * (F6_A2 p + 10) / (3 * F6_A1 p * F6_A2 p)) * PowerSeries.X)
    (F6_step3 p)

private def F6_step1 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 ((p + 1) * (2 * p + 1) * F6_A1 p / (10 * p))
    (1 + PowerSeries.C (20 / (3 * F6_A1 p)) * PowerSeries.X)
    (F6_step2 p)

private theorem F6_step1_eq {p : ℚ} (k : ℕ) (hp : p = (k : ℚ) + 1) :
    F6_step1 p = sec2_F6_F1 p := by
  obtain ⟨hp0, hp1, hp2, hA1, hA2, hA3, hA4⟩ := F6_A_ne_zero k hp
  let F₀ := motzkinPowSeries ℚ 6
  have hF6 := motzkinPowSeries_functional_eq_six ℚ
  let A1 := F6_A1 p
  let A2 := F6_A2 p
  let A3 := F6_A3 p
  let A4 := F6_A4 p
  let c1 := (p + 1) * (2 * p + 1) * A1 / (10 * p)
  let c2 := 20 * A2 / (9 * A1 ^ 2)
  let c3 := -9 * A1 * A3 / (2 * (2 * p + 1) * A2 ^ 2)
  let c4 := 9 * A2 * A4 / (2 * (2 * p + 1) * A3 ^ 2)
  let c5 := 20 * A3 / (9 * A4 ^ 2)
  let c6 := -p * (2 * p + 1) * A4 / (10 * (p + 1))
  let b1 := 20 / (3 * A1)
  let b2 := -40 * (A2 + 10) / (3 * A1 * A2)
  let b3 := 60 * (A2 + A3) / (A2 * A3)
  let b4 := -40 * (A3 + 10) / (3 * A3 * A4)
  let b5 := 20 / (3 * A4)
  let d6_0 : ℚ := -9 - (p + 2) * (2 * p + 3) * F6_A1 (p + 1) / (10 * (p + 1))
  let d6_1 : ℚ := -4 - (-2 * (p + 2) * (2 * p + 3) / (3 * (p + 1)))
  let d6_2 : ℚ := 12 - 2 * (p + 2) * (2 * p + 3) / (p + 1)
  let d6_4 : ℚ := -2 - (-(p + 2) / (p + 1))
  let D6 : ℚ⟦X⟧ :=
    1 + (PowerSeries.C d6_0 * PowerSeries.X ^ 2 + PowerSeries.C d6_1 * PowerSeries.X ^ 3 +
      PowerSeries.C d6_2 * PowerSeries.X ^ 4 + PowerSeries.C d6_4 * PowerSeries.X ^ 6) * F₀
  let N6 : ℚ⟦X⟧ := PowerSeries.C c6 * F₀
  have h6 : F6_step6 p * D6 = N6 := by
    have hraw := tauPrev_mul_denom 0 c6 (uL := 1 + PowerSeries.C (-6 : ℚ) * PowerSeries.X)
      (G := sec2_F6_F1 (p + 1)) (D_next := 1) (N_next := sec2_F6_F1 (p + 1))
      (by simp) (mul_one _)
    change F6_step6 p * ((1 + PowerSeries.C (-6 : ℚ) * PowerSeries.X) * 1 -
      PowerSeries.X ^ (0 + 2) * sec2_F6_F1 (p + 1)) =
      PowerSeries.C c6 * PowerSeries.X ^ 0 * 1 at hraw
    have hmulF0 :
        F₀ * ((1 + PowerSeries.C (-6 : ℚ) * PowerSeries.X) * 1 -
          PowerSeries.X ^ (0 + 2) * sec2_F6_F1 (p + 1)) = D6 := by
      dsimp [D6, d6_0, d6_1, d6_2, d6_4, sec2_F6_F1, F₀]
      have h0 : PowerSeries.C (-9 - (p + 2) * (2 * p + 3) * F6_A1 (p + 1) / (10 * (p + 1))) =
          -9 - PowerSeries.C
            ((p + 1 + 1) * (2 * (p + 1) + 1) * F6_A1 (p + 1) / (10 * (p + 1))) := by
        rw [← map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 9, ← map_neg, ← map_sub]
        congr 1; ring
      have h1 : PowerSeries.C (-4 - -2 * (p + 2) * (2 * p + 3) / (3 * (p + 1))) =
          -4 - PowerSeries.C (-2 * (p + 1 + 1) * (2 * (p + 1) + 1) / (3 * (p + 1))) := by
        rw [← map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 4, ← map_neg, ← map_sub]
        congr 1; ring
      have h2 : PowerSeries.C (12 - 2 * (p + 2) * (2 * p + 3) / (p + 1)) =
          12 - PowerSeries.C (2 * (p + 1 + 1) * (2 * (p + 1) + 1) / (p + 1)) := by
        rw [← map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 12, ← map_sub]
        congr 1; ring
      have h4 : PowerSeries.C (-2 - -(p + 2) / (p + 1)) =
          -2 - PowerSeries.C (-(p + 1 + 1) / (p + 1)) := by
        rw [← map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 2, ← map_neg, ← map_sub]
        congr 1; ring
      rw [h0, h1, h2, h4]
      simp only [map_neg, map_ofNat]
      linear_combination hF6
    calc
      F6_step6 p * D6
        = F₀ * (F6_step6 p * ((1 + PowerSeries.C (-6 : ℚ) * PowerSeries.X) * 1 -
            PowerSeries.X ^ (0 + 2) * sec2_F6_F1 (p + 1))) := by rw [← hmulF0]; ring
      _ = F₀ * (PowerSeries.C c6 * PowerSeries.X ^ 0 * 1) := by rw [hraw]
      _ = N6 := by dsimp [N6]; ring
  let D5 : ℚ⟦X⟧ :=
    1 + PowerSeries.C (20 / (3 * A4)) * PowerSeries.X +
      (PowerSeries.C (-2 * p * (2 * p + 1) * A3 / (9 * (p + 1) * A4)) * PowerSeries.X ^ 4 +
        PowerSeries.C (-40 * p * (2 * p + 1) / (3 * (p + 1) * A4)) * PowerSeries.X ^ 5 +
        PowerSeries.C (-p / (p + 1)) * PowerSeries.X ^ 6 +
        PowerSeries.C (-20 * p / (3 * (p + 1) * A4)) * PowerSeries.X ^ 7) * F₀
  have hA1' : A1 ≠ 0 := hA1
  have hA2' : A2 ≠ 0 := hA2
  have hA3' : A3 ≠ 0 := hA3
  have hA4' : A4 ≠ 0 := hA4
  have hD5 : (1 + PowerSeries.C b5 * PowerSeries.X) * D6 - PowerSeries.X ^ 2 * N6 = D5 := by
    have hq2 : d6_0 - c6 = 0 := by
      dsimp [d6_0, c6]; field_simp [hp1]; dsimp [A4, F6_A1, F6_A4]; ring
    have hq3 : d6_1 + b5 * d6_0 = 0 := by
      dsimp [d6_1, d6_0, b5]; field_simp [hp1, hA4']; dsimp [A4, F6_A1, F6_A4]; ring
    have hq4 : d6_2 + b5 * d6_1 = -2 * p * (2 * p + 1) * A3 / (9 * (p + 1) * A4) := by
      dsimp [d6_2, d6_1, b5]; field_simp [hp1, hA4']; dsimp [A3, A4, F6_A3, F6_A4]; ring
    have hq5 : b5 * d6_2 = -40 * p * (2 * p + 1) / (3 * (p + 1) * A4) := by
      dsimp [d6_2, b5]; field_simp [hp1, hA4']; ring
    have hq6 : d6_4 = -p / (p + 1) := by
      dsimp [d6_4]; field_simp [hp1]; ring
    have hq7 : b5 * d6_4 = -20 * p / (3 * (p + 1) * A4) := by
      dsimp [d6_4, b5]; field_simp [hp1, hA4']; ring
    dsimp [D6, N6, D5]
    have hC : ∀ a b : ℚ, PowerSeries.C a * PowerSeries.C b = PowerSeries.C (a * b) :=
      fun a b => (map_mul _ a b).symm
    have hCadd : ∀ a b : ℚ, PowerSeries.C a + PowerSeries.C b = PowerSeries.C (a + b) :=
      fun a b => (map_add _ a b).symm
    have hCsub : ∀ a b : ℚ, PowerSeries.C a - PowerSeries.C b = PowerSeries.C (a - b) :=
      fun a b => (map_sub _ a b).symm
    calc
      (1 + PowerSeries.C b5 * PowerSeries.X) *
          (1 + (PowerSeries.C d6_0 * PowerSeries.X ^ 2 + PowerSeries.C d6_1 * PowerSeries.X ^ 3 +
            PowerSeries.C d6_2 * PowerSeries.X ^ 4 + PowerSeries.C d6_4 * PowerSeries.X ^ 6) * F₀) -
          PowerSeries.X ^ 2 * (PowerSeries.C c6 * F₀)
        = 1 + PowerSeries.C b5 * PowerSeries.X +
            ((PowerSeries.C d6_0 - PowerSeries.C c6) * PowerSeries.X ^ 2 +
              (PowerSeries.C d6_1 + PowerSeries.C b5 * PowerSeries.C d6_0) * PowerSeries.X ^ 3 +
              (PowerSeries.C d6_2 + PowerSeries.C b5 * PowerSeries.C d6_1) * PowerSeries.X ^ 4 +
              (PowerSeries.C b5 * PowerSeries.C d6_2) * PowerSeries.X ^ 5 +
              PowerSeries.C d6_4 * PowerSeries.X ^ 6 +
              (PowerSeries.C b5 * PowerSeries.C d6_4) * PowerSeries.X ^ 7) * F₀ := by ring
      _ = 1 + PowerSeries.C (20 / (3 * A4)) * PowerSeries.X +
            (PowerSeries.C (-2 * p * (2 * p + 1) * A3 / (9 * (p + 1) * A4)) * PowerSeries.X ^ 4 +
              PowerSeries.C (-40 * p * (2 * p + 1) / (3 * (p + 1) * A4)) * PowerSeries.X ^ 5 +
              PowerSeries.C (-p / (p + 1)) * PowerSeries.X ^ 6 +
              PowerSeries.C (-20 * p / (3 * (p + 1) * A4)) * PowerSeries.X ^ 7) * F₀ := by
          rw [hC, hC, hC, hC, hCsub, hCadd, hCadd, hq2, hq3, hq4, hq5, hq7, hq6]
          simp only [map_zero, zero_mul, zero_add, b5]
  have h5 : F6_step5 p * D5 = PowerSeries.C c5 * D6 := by
    have hraw := tauPrev_mul_denom 0 c5 (uL := 1 + PowerSeries.C b5 * PowerSeries.X)
      (G := F6_step6 p) (D_next := D6) (N_next := N6) (by simp) h6
    change F6_step5 p * ((1 + PowerSeries.C b5 * PowerSeries.X) * D6 -
      PowerSeries.X ^ (0 + 2) * N6) = PowerSeries.C c5 * PowerSeries.X ^ 0 * D6 at hraw
    simpa [hD5] using hraw
  let D4 : ℚ⟦X⟧ :=
    1 + PowerSeries.C (-60 / A3) * PowerSeries.X + PowerSeries.C (-180 / A3) * PowerSeries.X ^ 2 +
      (PowerSeries.C (-p * A2 / ((p + 1) * A3)) * PowerSeries.X ^ 6 +
        PowerSeries.C (60 * p / ((p + 1) * A3)) * PowerSeries.X ^ 7 +
        PowerSeries.C (180 * p / ((p + 1) * A3)) * PowerSeries.X ^ 8) * F₀
  have hD4 :
      (1 + PowerSeries.C b4 * PowerSeries.X) * D5 -
        PowerSeries.X ^ 2 * (PowerSeries.C c5 * D6) = D4 := by
    let u51 := 20 / (3 * A4)
    let v54 := -2 * p * (2 * p + 1) * A3 / (9 * (p + 1) * A4)
    let v55 := -40 * p * (2 * p + 1) / (3 * (p + 1) * A4)
    let v56 := -p / (p + 1)
    let v57 := -20 * p / (3 * (p + 1) * A4)
    have hu1 : u51 + b4 = -60 / A3 := by
      dsimp [u51, b4]; field_simp [hA3', hA4']; dsimp [A3, A4, F6_A3, F6_A4]; ring
    have hu2 : b4 * u51 - c5 = -180 / A3 := by
      dsimp [u51, b4, c5]; field_simp [hA3', hA4']; dsimp [A3, A4, F6_A3, F6_A4]; ring
    have hv4 : v54 - c5 * d6_0 = 0 := by
      dsimp [v54, c5, d6_0]; field_simp [hp1, hA4']; dsimp [A3, A4, F6_A1, F6_A3, F6_A4]; ring
    have hv5 : v55 + b4 * v54 - c5 * d6_1 = 0 := by
      dsimp [v55, v54, b4, c5, d6_1]; field_simp [hp1, hA3', hA4']
      dsimp [A3, A4, F6_A3, F6_A4]; ring
    have hv6 : v56 + b4 * v55 - c5 * d6_2 = -p * A2 / ((p + 1) * A3) := by
      dsimp [v56, v55, b4, c5, d6_2]; field_simp [hp1, hA3', hA4']
      dsimp [A2, A3, A4, F6_A2, F6_A3, F6_A4]; ring
    have hv7 : v57 + b4 * v56 = 60 * p / ((p + 1) * A3) := by
      dsimp [v57, v56, b4]; field_simp [hp1, hA3', hA4']; dsimp [A3, A4, F6_A3, F6_A4]; ring
    have hv8 : b4 * v57 - c5 * d6_4 = 180 * p / ((p + 1) * A3) := by
      dsimp [v57, b4, c5, d6_4]; field_simp [hp1, hA3', hA4']; dsimp [A3, A4, F6_A3, F6_A4]; ring
    have hC : ∀ a b : ℚ, PowerSeries.C a * PowerSeries.C b = PowerSeries.C (a * b) :=
      fun a b => (map_mul _ a b).symm
    have hCadd : ∀ a b : ℚ, PowerSeries.C a + PowerSeries.C b = PowerSeries.C (a + b) :=
      fun a b => (map_add _ a b).symm
    have hCsub : ∀ a b : ℚ, PowerSeries.C a - PowerSeries.C b = PowerSeries.C (a - b) :=
      fun a b => (map_sub _ a b).symm
    change (1 + PowerSeries.C b4 * PowerSeries.X) *
        (1 + PowerSeries.C u51 * PowerSeries.X +
          (PowerSeries.C v54 * PowerSeries.X ^ 4 + PowerSeries.C v55 * PowerSeries.X ^ 5 +
            PowerSeries.C v56 * PowerSeries.X ^ 6 + PowerSeries.C v57 * PowerSeries.X ^ 7) * F₀) -
      PowerSeries.X ^ 2 * (PowerSeries.C c5 *
        (1 + (PowerSeries.C d6_0 * PowerSeries.X ^ 2 + PowerSeries.C d6_1 * PowerSeries.X ^ 3 +
          PowerSeries.C d6_2 * PowerSeries.X ^ 4 + PowerSeries.C d6_4 * PowerSeries.X ^ 6) * F₀)) =
      D4
    calc
      (1 + PowerSeries.C b4 * PowerSeries.X) *
          (1 + PowerSeries.C u51 * PowerSeries.X +
            (PowerSeries.C v54 * PowerSeries.X ^ 4 + PowerSeries.C v55 * PowerSeries.X ^ 5 +
              PowerSeries.C v56 * PowerSeries.X ^ 6 + PowerSeries.C v57 * PowerSeries.X ^ 7) * F₀) -
        PowerSeries.X ^ 2 * (PowerSeries.C c5 *
          (1 + (PowerSeries.C d6_0 * PowerSeries.X ^ 2 + PowerSeries.C d6_1 * PowerSeries.X ^ 3 +
            PowerSeries.C d6_2 * PowerSeries.X ^ 4 + PowerSeries.C d6_4 * PowerSeries.X ^ 6) * F₀))
        = 1 + (PowerSeries.C u51 + PowerSeries.C b4) * PowerSeries.X +
            (PowerSeries.C b4 * PowerSeries.C u51 - PowerSeries.C c5) * PowerSeries.X ^ 2 +
            ((PowerSeries.C v54 - PowerSeries.C c5 * PowerSeries.C d6_0) * PowerSeries.X ^ 4 +
              (PowerSeries.C v55 + PowerSeries.C b4 * PowerSeries.C v54 -
                PowerSeries.C c5 * PowerSeries.C d6_1) * PowerSeries.X ^ 5 +
              (PowerSeries.C v56 + PowerSeries.C b4 * PowerSeries.C v55 -
                PowerSeries.C c5 * PowerSeries.C d6_2) * PowerSeries.X ^ 6 +
              (PowerSeries.C v57 + PowerSeries.C b4 * PowerSeries.C v56) * PowerSeries.X ^ 7 +
              (PowerSeries.C b4 * PowerSeries.C v57 -
                PowerSeries.C c5 * PowerSeries.C d6_4) * PowerSeries.X ^ 8) * F₀ := by ring
      _ = D4 := by
          simp only [hC, hCadd, hCsub, hu1, hu2, hv4, hv5, hv6, hv7, hv8, map_zero, zero_mul,
            zero_add, D4]
  have h4 : F6_step4 p * D4 = PowerSeries.C c4 * D5 := by
    have hraw := tauPrev_mul_denom 0 c4 (uL := 1 + PowerSeries.C b4 * PowerSeries.X)
      (G := F6_step5 p) (D_next := D5) (N_next := PowerSeries.C c5 * D6) (by simp) h5
    change F6_step4 p * ((1 + PowerSeries.C b4 * PowerSeries.X) * D5 -
      PowerSeries.X ^ (0 + 2) * (PowerSeries.C c5 * D6)) =
      PowerSeries.C c4 * PowerSeries.X ^ 0 * D5 at hraw
    simpa [hD4] using hraw
  let D3 : ℚ⟦X⟧ :=
    1 + PowerSeries.C (60 / A2) * PowerSeries.X +
      PowerSeries.C (-9 * A1 / (2 * (2 * p + 1) * A2)) * PowerSeries.X ^ 2 +
      PowerSeries.C (-30 / ((2 * p + 1) * A2)) * PowerSeries.X ^ 3 +
      (PowerSeries.C (9 * p * A1 / (2 * (p + 1) * (2 * p + 1) * A2)) * PowerSeries.X ^ 8 +
        PowerSeries.C (30 * p / ((p + 1) * (2 * p + 1) * A2)) * PowerSeries.X ^ 9) * F₀
  have hD3 :
      (1 + PowerSeries.C b3 * PowerSeries.X) * D4 -
        PowerSeries.X ^ 2 * (PowerSeries.C c4 * D5) = D3 := by
    let u51 := 20 / (3 * A4)
    let v54 := -2 * p * (2 * p + 1) * A3 / (9 * (p + 1) * A4)
    let v55 := -40 * p * (2 * p + 1) / (3 * (p + 1) * A4)
    let v56 := -p / (p + 1)
    let v57 := -20 * p / (3 * (p + 1) * A4)
    let u41 := -60 / A3
    let u42 := -180 / A3
    let v46 := -p * A2 / ((p + 1) * A3)
    let v47 := 60 * p / ((p + 1) * A3)
    let v48 := 180 * p / ((p + 1) * A3)
    have hp2' : 1 + p * 2 ≠ 0 := by linarith
    have hp2'' : p * 2 + 1 ≠ 0 := by linarith
    have hu1 : u41 + b3 = 60 / A2 := by
      dsimp [u41, b3]; field_simp [hA2', hA3']; dsimp [A2, A3, F6_A2, F6_A3]; ring
    have hu2 : u42 + b3 * u41 - c4 = -9 * A1 / (2 * (2 * p + 1) * A2) := by
      dsimp [u42, u41, b3, c4]; field_simp [hp2, hp2', hp2'', hA2', hA3']
      dsimp [A1, A2, A3, A4, F6_A1, F6_A2, F6_A3, F6_A4]; ring
    have hu3 : b3 * u42 - c4 * u51 = -30 / ((2 * p + 1) * A2) := by
      dsimp [u42, b3, c4, u51]; field_simp [hp2, hp2', hp2'', hA2', hA3', hA4']
      dsimp [A2, A3, A4, F6_A2, F6_A3, F6_A4]; ring
    have hv6 : v46 - c4 * v54 = 0 := by
      dsimp [v46, c4, v54]; field_simp [hp1, hp2, hp2', hp2'', hA3', hA4']
      dsimp [A2, A3, A4, F6_A2, F6_A3, F6_A4]; ring
    have hv7 : v47 + b3 * v46 - c4 * v55 = 0 := by
      dsimp [v47, v46, b3, c4, v55]; field_simp [hp1, hp2, hp2', hp2'', hA2', hA3', hA4']
      dsimp [A2, A3, A4, F6_A2, F6_A3, F6_A4]; ring
    have hv8 : v48 + b3 * v47 - c4 * v56 = 9 * p * A1 / (2 * (p + 1) * (2 * p + 1) * A2) := by
      dsimp [v48, v47, b3, c4, v56]; field_simp [hp1, hp2, hp2', hp2'', hA2', hA3']
      dsimp [A1, A2, A3, A4, F6_A1, F6_A2, F6_A3, F6_A4]; ring
    have hv9 : b3 * v48 - c4 * v57 = 30 * p / ((p + 1) * (2 * p + 1) * A2) := by
      dsimp [v48, b3, c4, v57]; field_simp [hp1, hp2, hp2', hp2'', hA2', hA3', hA4']
      dsimp [A2, A3, A4, F6_A2, F6_A3, F6_A4]; ring
    have hC : ∀ a b : ℚ, PowerSeries.C a * PowerSeries.C b = PowerSeries.C (a * b) :=
      fun a b => (map_mul _ a b).symm
    have hCadd : ∀ a b : ℚ, PowerSeries.C a + PowerSeries.C b = PowerSeries.C (a + b) :=
      fun a b => (map_add _ a b).symm
    have hCsub : ∀ a b : ℚ, PowerSeries.C a - PowerSeries.C b = PowerSeries.C (a - b) :=
      fun a b => (map_sub _ a b).symm
    change (1 + PowerSeries.C b3 * PowerSeries.X) *
        (1 + PowerSeries.C u41 * PowerSeries.X + PowerSeries.C u42 * PowerSeries.X ^ 2 +
          (PowerSeries.C v46 * PowerSeries.X ^ 6 + PowerSeries.C v47 * PowerSeries.X ^ 7 +
            PowerSeries.C v48 * PowerSeries.X ^ 8) * F₀) -
      PowerSeries.X ^ 2 * (PowerSeries.C c4 *
        (1 + PowerSeries.C u51 * PowerSeries.X +
          (PowerSeries.C v54 * PowerSeries.X ^ 4 + PowerSeries.C v55 * PowerSeries.X ^ 5 +
            PowerSeries.C v56 * PowerSeries.X ^ 6 + PowerSeries.C v57 * PowerSeries.X ^ 7) * F₀)) =
      D3
    calc
      (1 + PowerSeries.C b3 * PowerSeries.X) *
          (1 + PowerSeries.C u41 * PowerSeries.X + PowerSeries.C u42 * PowerSeries.X ^ 2 +
            (PowerSeries.C v46 * PowerSeries.X ^ 6 + PowerSeries.C v47 * PowerSeries.X ^ 7 +
              PowerSeries.C v48 * PowerSeries.X ^ 8) * F₀) -
        PowerSeries.X ^ 2 * (PowerSeries.C c4 *
          (1 + PowerSeries.C u51 * PowerSeries.X +
            (PowerSeries.C v54 * PowerSeries.X ^ 4 + PowerSeries.C v55 * PowerSeries.X ^ 5 +
              PowerSeries.C v56 * PowerSeries.X ^ 6 + PowerSeries.C v57 * PowerSeries.X ^ 7) * F₀))
        = 1 + (PowerSeries.C u41 + PowerSeries.C b3) * PowerSeries.X +
            (PowerSeries.C u42 + PowerSeries.C b3 * PowerSeries.C u41 -
              PowerSeries.C c4) * PowerSeries.X ^ 2 +
            (PowerSeries.C b3 * PowerSeries.C u42 -
              PowerSeries.C c4 * PowerSeries.C u51) * PowerSeries.X ^ 3 +
            ((PowerSeries.C v46 - PowerSeries.C c4 * PowerSeries.C v54) * PowerSeries.X ^ 6 +
              (PowerSeries.C v47 + PowerSeries.C b3 * PowerSeries.C v46 -
                PowerSeries.C c4 * PowerSeries.C v55) * PowerSeries.X ^ 7 +
              (PowerSeries.C v48 + PowerSeries.C b3 * PowerSeries.C v47 -
                PowerSeries.C c4 * PowerSeries.C v56) * PowerSeries.X ^ 8 +
              (PowerSeries.C b3 * PowerSeries.C v48 -
                PowerSeries.C c4 * PowerSeries.C v57) * PowerSeries.X ^ 9) * F₀ := by ring
      _ = D3 := by
          simp only [hC, hCadd, hCsub, hu1, hu2, hu3, hv6, hv7, hv8, hv9, map_zero, zero_mul,
            zero_add, D3]
  have h3 : F6_step3 p * D3 = PowerSeries.C c3 * D4 := by
    have hraw := tauPrev_mul_denom 0 c3 (uL := 1 + PowerSeries.C b3 * PowerSeries.X)
      (G := F6_step4 p) (D_next := D4) (N_next := PowerSeries.C c4 * D5) (by simp) h4
    change F6_step3 p * ((1 + PowerSeries.C b3 * PowerSeries.X) * D4 -
      PowerSeries.X ^ (0 + 2) * (PowerSeries.C c4 * D5)) =
      PowerSeries.C c3 * PowerSeries.X ^ 0 * D4 at hraw
    simpa [hD3] using hraw
  let D2 : ℚ⟦X⟧ :=
    1 + PowerSeries.C (-20 / (3 * A1)) * PowerSeries.X +
      PowerSeries.C (20 / A1) * PowerSeries.X ^ 2 +
      PowerSeries.C (-10 / ((2 * p + 1) * A1)) * PowerSeries.X ^ 4 +
      PowerSeries.C (10 * p / ((p + 1) * (2 * p + 1) * A1)) * PowerSeries.X ^ 10 * F₀
  have hD2 :
      (1 + PowerSeries.C b2 * PowerSeries.X) * D3 -
        PowerSeries.X ^ 2 * (PowerSeries.C c3 * D4) = D2 := by
    let u41 := -60 / A3
    let u42 := -180 / A3
    let v46 := -p * A2 / ((p + 1) * A3)
    let v47 := 60 * p / ((p + 1) * A3)
    let v48 := 180 * p / ((p + 1) * A3)
    let u31 := 60 / A2
    let u32 := -9 * A1 / (2 * (2 * p + 1) * A2)
    let u33 := -30 / ((2 * p + 1) * A2)
    let v38 := 9 * p * A1 / (2 * (p + 1) * (2 * p + 1) * A2)
    let v39 := 30 * p / ((p + 1) * (2 * p + 1) * A2)
    have hu1 : u31 + b2 = -20 / (3 * A1) := by
      dsimp [u31, b2]; field_simp [hA1', hA2']; dsimp [A1, A2, F6_A1, F6_A2]; ring
    have hu2 : u32 + b2 * u31 - c3 = 20 / A1 := by
      dsimp [u32, u31, b2, c3]; field_simp [hp2, hA1', hA2']
      dsimp [A1, A2, A3, F6_A1, F6_A2, F6_A3]; ring
    have hu3 : u33 + b2 * u32 - c3 * u41 = 0 := by
      dsimp [u33, u32, b2, c3, u41]; field_simp [hp2, hA1', hA2', hA3']
      dsimp [A1, A2, A3, F6_A1, F6_A2, F6_A3]; ring
    have hu4 : b2 * u33 - c3 * u42 = -10 / ((2 * p + 1) * A1) := by
      dsimp [u33, b2, c3, u42]; field_simp [hp2, hA1', hA2', hA3']
      dsimp [A1, A2, A3, F6_A1, F6_A2, F6_A3]; ring
    have hv8 : v38 - c3 * v46 = 0 := by
      dsimp [v38, c3, v46]; field_simp [hp1, hp2, hA2', hA3']
      dsimp [A1, A2, A3, F6_A1, F6_A2, F6_A3]; ring
    have hv9 : v39 + b2 * v38 - c3 * v47 = 0 := by
      dsimp [v39, v38, b2, c3, v47]; field_simp [hp1, hp2, hA1', hA2', hA3']
      dsimp [A1, A2, A3, F6_A1, F6_A2, F6_A3]; ring
    have hv10 : b2 * v39 - c3 * v48 = 10 * p / ((p + 1) * (2 * p + 1) * A1) := by
      dsimp [v39, b2, c3, v48]; field_simp [hp1, hp2, hA1', hA2', hA3']
      dsimp [A1, A2, A3, F6_A1, F6_A2, F6_A3]; ring
    have hC : ∀ a b : ℚ, PowerSeries.C a * PowerSeries.C b = PowerSeries.C (a * b) :=
      fun a b => (map_mul _ a b).symm
    have hCadd : ∀ a b : ℚ, PowerSeries.C a + PowerSeries.C b = PowerSeries.C (a + b) :=
      fun a b => (map_add _ a b).symm
    have hCsub : ∀ a b : ℚ, PowerSeries.C a - PowerSeries.C b = PowerSeries.C (a - b) :=
      fun a b => (map_sub _ a b).symm
    change (1 + PowerSeries.C b2 * PowerSeries.X) *
        (1 + PowerSeries.C u31 * PowerSeries.X + PowerSeries.C u32 * PowerSeries.X ^ 2 +
          PowerSeries.C u33 * PowerSeries.X ^ 3 +
          (PowerSeries.C v38 * PowerSeries.X ^ 8 + PowerSeries.C v39 * PowerSeries.X ^ 9) * F₀) -
      PowerSeries.X ^ 2 * (PowerSeries.C c3 *
        (1 + PowerSeries.C u41 * PowerSeries.X + PowerSeries.C u42 * PowerSeries.X ^ 2 +
          (PowerSeries.C v46 * PowerSeries.X ^ 6 + PowerSeries.C v47 * PowerSeries.X ^ 7 +
            PowerSeries.C v48 * PowerSeries.X ^ 8) * F₀)) =
      D2
    calc
      (1 + PowerSeries.C b2 * PowerSeries.X) *
          (1 + PowerSeries.C u31 * PowerSeries.X + PowerSeries.C u32 * PowerSeries.X ^ 2 +
            PowerSeries.C u33 * PowerSeries.X ^ 3 +
            (PowerSeries.C v38 * PowerSeries.X ^ 8 + PowerSeries.C v39 * PowerSeries.X ^ 9) * F₀) -
        PowerSeries.X ^ 2 * (PowerSeries.C c3 *
          (1 + PowerSeries.C u41 * PowerSeries.X + PowerSeries.C u42 * PowerSeries.X ^ 2 +
            (PowerSeries.C v46 * PowerSeries.X ^ 6 + PowerSeries.C v47 * PowerSeries.X ^ 7 +
              PowerSeries.C v48 * PowerSeries.X ^ 8) * F₀))
        = 1 + (PowerSeries.C u31 + PowerSeries.C b2) * PowerSeries.X +
            (PowerSeries.C u32 + PowerSeries.C b2 * PowerSeries.C u31 -
              PowerSeries.C c3) * PowerSeries.X ^ 2 +
            (PowerSeries.C u33 + PowerSeries.C b2 * PowerSeries.C u32 -
              PowerSeries.C c3 * PowerSeries.C u41) * PowerSeries.X ^ 3 +
            (PowerSeries.C b2 * PowerSeries.C u33 -
              PowerSeries.C c3 * PowerSeries.C u42) * PowerSeries.X ^ 4 +
            ((PowerSeries.C v38 - PowerSeries.C c3 * PowerSeries.C v46) * PowerSeries.X ^ 8 +
              (PowerSeries.C v39 + PowerSeries.C b2 * PowerSeries.C v38 -
                PowerSeries.C c3 * PowerSeries.C v47) * PowerSeries.X ^ 9 +
              (PowerSeries.C b2 * PowerSeries.C v39 -
                PowerSeries.C c3 * PowerSeries.C v48) * PowerSeries.X ^ 10) * F₀ := by ring
      _ = D2 := by
          simp only [hC, hCadd, hCsub, hu1, hu2, hu3, hu4, hv8, hv9, hv10, map_zero, zero_mul,
            zero_add, add_zero, D2]
  have h2 : F6_step2 p * D2 = PowerSeries.C c2 * D3 := by
    have hraw := tauPrev_mul_denom 0 c2 (uL := 1 + PowerSeries.C b2 * PowerSeries.X)
      (G := F6_step3 p) (D_next := D3) (N_next := PowerSeries.C c3 * D4) (by simp) h3
    change F6_step2 p * ((1 + PowerSeries.C b2 * PowerSeries.X) * D3 -
      PowerSeries.X ^ (0 + 2) * (PowerSeries.C c3 * D4)) =
      PowerSeries.C c2 * PowerSeries.X ^ 0 * D3 at hraw
    simpa [hD2] using hraw
  have hD1 :
      (1 + PowerSeries.C b1 * PowerSeries.X) * D2 -
        PowerSeries.X ^ 2 * (PowerSeries.C c2 * D3) = 1 := by
    let u31 := 60 / A2
    let u32 := -9 * A1 / (2 * (2 * p + 1) * A2)
    let u33 := -30 / ((2 * p + 1) * A2)
    let v38 := 9 * p * A1 / (2 * (p + 1) * (2 * p + 1) * A2)
    let v39 := 30 * p / ((p + 1) * (2 * p + 1) * A2)
    let u21 := -20 / (3 * A1)
    let u22 := 20 / A1
    let u24 := -10 / ((2 * p + 1) * A1)
    let v210 := 10 * p / ((p + 1) * (2 * p + 1) * A1)
    have hu1 : u21 + b1 = 0 := by dsimp [u21, b1]; field_simp [hA1']; ring
    have hu2 : u22 + b1 * u21 - c2 = 0 := by
      dsimp [u22, u21, b1, c2]; field_simp [hA1']; dsimp [A1, A2, F6_A1, F6_A2]; ring
    have hu3 : b1 * u22 - c2 * u31 = 0 := by
      dsimp [u22, b1, c2, u31]; field_simp [hA1', hA2']; dsimp [A1, A2, F6_A1, F6_A2]; ring
    have hu4 : u24 - c2 * u32 = 0 := by
      dsimp [u24, c2, u32]; field_simp [hp2, hA1', hA2']; dsimp [A1, A2, F6_A1, F6_A2]; ring
    have hu5 : b1 * u24 - c2 * u33 = 0 := by
      dsimp [u24, b1, c2, u33]; field_simp [hp2, hA1', hA2']; dsimp [A1, A2, F6_A1, F6_A2]; ring
    have hv10 : v210 - c2 * v38 = 0 := by
      dsimp [v210, c2, v38]; field_simp [hp1, hp2, hA1', hA2']; dsimp [A1, A2, F6_A1, F6_A2]; ring
    have hv11 : b1 * v210 - c2 * v39 = 0 := by
      dsimp [v210, b1, c2, v39]; field_simp [hp1, hp2, hA1', hA2']
      dsimp [A1, A2, F6_A1, F6_A2]; ring
    have hC : ∀ a b : ℚ, PowerSeries.C a * PowerSeries.C b = PowerSeries.C (a * b) :=
      fun a b => (map_mul _ a b).symm
    have hCadd : ∀ a b : ℚ, PowerSeries.C a + PowerSeries.C b = PowerSeries.C (a + b) :=
      fun a b => (map_add _ a b).symm
    have hCsub : ∀ a b : ℚ, PowerSeries.C a - PowerSeries.C b = PowerSeries.C (a - b) :=
      fun a b => (map_sub _ a b).symm
    change (1 + PowerSeries.C b1 * PowerSeries.X) *
        (1 + PowerSeries.C u21 * PowerSeries.X + PowerSeries.C u22 * PowerSeries.X ^ 2 +
          PowerSeries.C u24 * PowerSeries.X ^ 4 + PowerSeries.C v210 * PowerSeries.X ^ 10 * F₀) -
      PowerSeries.X ^ 2 * (PowerSeries.C c2 *
        (1 + PowerSeries.C u31 * PowerSeries.X + PowerSeries.C u32 * PowerSeries.X ^ 2 +
          PowerSeries.C u33 * PowerSeries.X ^ 3 +
          (PowerSeries.C v38 * PowerSeries.X ^ 8 + PowerSeries.C v39 * PowerSeries.X ^ 9) * F₀)) =
      1
    calc
      (1 + PowerSeries.C b1 * PowerSeries.X) *
          (1 + PowerSeries.C u21 * PowerSeries.X + PowerSeries.C u22 * PowerSeries.X ^ 2 +
            PowerSeries.C u24 * PowerSeries.X ^ 4 + PowerSeries.C v210 * PowerSeries.X ^ 10 * F₀) -
        PowerSeries.X ^ 2 * (PowerSeries.C c2 *
          (1 + PowerSeries.C u31 * PowerSeries.X + PowerSeries.C u32 * PowerSeries.X ^ 2 +
            PowerSeries.C u33 * PowerSeries.X ^ 3 +
            (PowerSeries.C v38 * PowerSeries.X ^ 8 + PowerSeries.C v39 * PowerSeries.X ^ 9) * F₀))
        = 1 + (PowerSeries.C u21 + PowerSeries.C b1) * PowerSeries.X +
            (PowerSeries.C u22 + PowerSeries.C b1 * PowerSeries.C u21 -
              PowerSeries.C c2) * PowerSeries.X ^ 2 +
            (PowerSeries.C b1 * PowerSeries.C u22 -
              PowerSeries.C c2 * PowerSeries.C u31) * PowerSeries.X ^ 3 +
            (PowerSeries.C u24 - PowerSeries.C c2 * PowerSeries.C u32) * PowerSeries.X ^ 4 +
            (PowerSeries.C b1 * PowerSeries.C u24 -
              PowerSeries.C c2 * PowerSeries.C u33) * PowerSeries.X ^ 5 +
            ((PowerSeries.C v210 - PowerSeries.C c2 * PowerSeries.C v38) * PowerSeries.X ^ 10 +
              (PowerSeries.C b1 * PowerSeries.C v210 -
                PowerSeries.C c2 * PowerSeries.C v39) * PowerSeries.X ^ 11) * F₀ := by ring
      _ = 1 := by
          simp only [hC, hCadd, hCsub, hu1, hu2, hu3, hu4, hu5, hv10, hv11, map_zero, zero_mul,
            add_zero]
  have h1 : F6_step1 p * 1 = PowerSeries.C c1 * D2 := by
    have hraw := tauPrev_mul_denom 0 c1 (uL := 1 + PowerSeries.C b1 * PowerSeries.X)
      (G := F6_step2 p) (D_next := D2) (N_next := PowerSeries.C c2 * D3) (by simp) h2
    change F6_step1 p * ((1 + PowerSeries.C b1 * PowerSeries.X) * D2 -
      PowerSeries.X ^ (0 + 2) * (PowerSeries.C c2 * D3)) =
      PowerSeries.C c1 * PowerSeries.X ^ 0 * D2 at hraw
    simpa [hD1] using hraw
  rw [mul_one] at h1
  rw [h1]
  have hN1 : PowerSeries.C c1 * D2 = sec2_F6_F1 p := by
    have hC : ∀ a b : ℚ, PowerSeries.C a * PowerSeries.C b = PowerSeries.C (a * b) :=
      fun a b => (map_mul _ a b).symm
    have hp2' : 1 + p * 2 ≠ 0 := by linarith
    have hp2'' : p * 2 + 1 ≠ 0 := by linarith
    have hq1 : c1 * (-20 / (3 * A1)) = -2 * (p + 1) * (2 * p + 1) / (3 * p) := by
      dsimp [c1]; field_simp [hp0, hA1']; ring
    have hq2 : c1 * (20 / A1) = 2 * (p + 1) * (2 * p + 1) / p := by
      dsimp [c1]; field_simp [hp0, hA1']; ring
    have hq4 : c1 * (-10 / ((2 * p + 1) * A1)) = -(p + 1) / p := by
      dsimp [c1]; field_simp [hp0, hp2, hp2', hp2'', hA1']
    have hq10 : c1 * (10 * p / ((p + 1) * (2 * p + 1) * A1)) = 1 := by
      dsimp [c1]; field_simp [hp0, hp1, hp2, hp2', hp2'', hA1']
    dsimp [D2, sec2_F6_F1, F₀]
    calc
      PowerSeries.C c1 *
          (1 + PowerSeries.C (-20 / (3 * A1)) * PowerSeries.X +
            PowerSeries.C (20 / A1) * PowerSeries.X ^ 2 +
            PowerSeries.C (-10 / ((2 * p + 1) * A1)) * PowerSeries.X ^ 4 +
            PowerSeries.C (10 * p / ((p + 1) * (2 * p + 1) * A1)) *
              PowerSeries.X ^ 10 * motzkinPowSeries ℚ 6)
        = PowerSeries.C c1 +
            (PowerSeries.C c1 * PowerSeries.C (-20 / (3 * A1))) * PowerSeries.X +
            (PowerSeries.C c1 * PowerSeries.C (20 / A1)) * PowerSeries.X ^ 2 +
            (PowerSeries.C c1 * PowerSeries.C (-10 / ((2 * p + 1) * A1))) * PowerSeries.X ^ 4 +
            (PowerSeries.C c1 * PowerSeries.C (10 * p / ((p + 1) * (2 * p + 1) * A1))) *
              PowerSeries.X ^ 10 * motzkinPowSeries ℚ 6 := by ring
      _ = PowerSeries.C ((p + 1) * (2 * p + 1) * F6_A1 p / (10 * p)) +
            PowerSeries.C (-2 * (p + 1) * (2 * p + 1) / (3 * p)) * PowerSeries.X +
            PowerSeries.C (2 * (p + 1) * (2 * p + 1) / p) * PowerSeries.X ^ 2 +
            PowerSeries.C (-(p + 1) / p) * PowerSeries.X ^ 4 +
            PowerSeries.X ^ 10 * motzkinPowSeries ℚ 6 := by
          simp only [hC, hq1, hq2, hq4, hq10, map_one, one_mul, c1, A1]
  exact hN1

private theorem sec2_F6_recursion_aux {p : ℚ} (k : ℕ) (hp : p = (k : ℚ) + 1) (m : ℕ) :
    hankelDet (m + 6) (sec2_F6_F1 p) =
      -((p + 1) / p) ^ 5 * hankelDet m (sec2_F6_F1 (p + 1)) := by
  obtain ⟨hp0, hp1, hp2, hA1, hA2, hA3, hA4⟩ := F6_A_ne_zero k hp
  rw [← F6_step1_eq k hp]
  have hs1 := hankelDet_tauPrev_d0 (m + 5)
    ((p + 1) * (2 * p + 1) * F6_A1 p / (10 * p))
    (20 / (3 * F6_A1 p)) (F6_step2 p)
  have hs2 := hankelDet_tauPrev_d0 (m + 4)
    (20 * F6_A2 p / (9 * F6_A1 p ^ 2))
    (-40 * (F6_A2 p + 10) / (3 * F6_A1 p * F6_A2 p)) (F6_step3 p)
  have hs3 := hankelDet_tauPrev_d0 (m + 3)
    (-9 * F6_A1 p * F6_A3 p / (2 * (2 * p + 1) * F6_A2 p ^ 2))
    (60 * (F6_A2 p + F6_A3 p) / (F6_A2 p * F6_A3 p)) (F6_step4 p)
  have hs4 := hankelDet_tauPrev_d0 (m + 2)
    (9 * F6_A2 p * F6_A4 p / (2 * (2 * p + 1) * F6_A3 p ^ 2))
    (-40 * (F6_A3 p + 10) / (3 * F6_A3 p * F6_A4 p)) (F6_step5 p)
  have hs5 := hankelDet_tauPrev_d0 (m + 1)
    (20 * F6_A3 p / (9 * F6_A4 p ^ 2))
    (20 / (3 * F6_A4 p)) (F6_step6 p)
  have hs6 := hankelDet_tauPrev_d0 m
    (-p * (2 * p + 1) * F6_A4 p / (10 * (p + 1)))
    (-6 : ℚ) (sec2_F6_F1 (p + 1))
  change hankelDet (m + 5 + 1) (F6_step1 p) =
    -((p + 1) / p) ^ 5 * hankelDet m (sec2_F6_F1 (p + 1))
  rw [F6_step1, hs1]
  change ((p + 1) * (2 * p + 1) * F6_A1 p / (10 * p)) ^ (m + 5 + 1) *
    hankelDet (m + 4 + 1) (F6_step2 p) =
    -((p + 1) / p) ^ 5 * hankelDet m (sec2_F6_F1 (p + 1))
  rw [F6_step2, hs2]
  change ((p + 1) * (2 * p + 1) * F6_A1 p / (10 * p)) ^ (m + 5 + 1) *
    ((20 * F6_A2 p / (9 * F6_A1 p ^ 2)) ^ (m + 4 + 1) *
      hankelDet (m + 3 + 1) (F6_step3 p)) =
    -((p + 1) / p) ^ 5 * hankelDet m (sec2_F6_F1 (p + 1))
  rw [F6_step3, hs3]
  change ((p + 1) * (2 * p + 1) * F6_A1 p / (10 * p)) ^ (m + 5 + 1) *
    ((20 * F6_A2 p / (9 * F6_A1 p ^ 2)) ^ (m + 4 + 1) *
      ((-9 * F6_A1 p * F6_A3 p / (2 * (2 * p + 1) * F6_A2 p ^ 2)) ^ (m + 3 + 1) *
        hankelDet (m + 2 + 1) (F6_step4 p))) =
    -((p + 1) / p) ^ 5 * hankelDet m (sec2_F6_F1 (p + 1))
  rw [F6_step4, hs4]
  change ((p + 1) * (2 * p + 1) * F6_A1 p / (10 * p)) ^ (m + 5 + 1) *
    ((20 * F6_A2 p / (9 * F6_A1 p ^ 2)) ^ (m + 4 + 1) *
      ((-9 * F6_A1 p * F6_A3 p / (2 * (2 * p + 1) * F6_A2 p ^ 2)) ^ (m + 3 + 1) *
        ((9 * F6_A2 p * F6_A4 p / (2 * (2 * p + 1) * F6_A3 p ^ 2)) ^ (m + 2 + 1) *
          hankelDet (m + 1 + 1) (F6_step5 p)))) =
    -((p + 1) / p) ^ 5 * hankelDet m (sec2_F6_F1 (p + 1))
  rw [F6_step5, hs5, F6_step6, hs6]
  let c1 := (p + 1) * (2 * p + 1) * F6_A1 p / (10 * p)
  let c2 := 20 * F6_A2 p / (9 * F6_A1 p ^ 2)
  let c3 := -9 * F6_A1 p * F6_A3 p / (2 * (2 * p + 1) * F6_A2 p ^ 2)
  let c4 := 9 * F6_A2 p * F6_A4 p / (2 * (2 * p + 1) * F6_A3 p ^ 2)
  let c5 := 20 * F6_A3 p / (9 * F6_A4 p ^ 2)
  let c6 := -p * (2 * p + 1) * F6_A4 p / (10 * (p + 1))
  have hp2' : p * 2 + 1 ≠ 0 := by linarith
  have hprod1 : c1 * c2 * c3 * c4 * c5 * c6 = 1 := by
    dsimp [c1, c2, c3, c4, c5, c6]
    field_simp [hp0, hp1, hp2, hp2', hA1, hA2, hA3, hA4]
    ring
  have hprod5 : c1 ^ 6 * c2 ^ 5 * c3 ^ 4 * c4 ^ 3 * c5 ^ 2 * c6 = -((p + 1) / p) ^ 5 := by
    dsimp [c1, c2, c3, c4, c5, c6]
    field_simp [hp0, hp1, hp2, hp2', hA1, hA2, hA3, hA4]
    ring
  have hpow :
      c1 ^ (m + 5 + 1) * (c2 ^ (m + 4 + 1) * (c3 ^ (m + 3 + 1) *
        (c4 ^ (m + 2 + 1) * (c5 ^ (m + 1 + 1) * c6 ^ (m + 1))))) =
        -((p + 1) / p) ^ 5 := by
    calc
      c1 ^ (m + 5 + 1) * (c2 ^ (m + 4 + 1) * (c3 ^ (m + 3 + 1) *
          (c4 ^ (m + 2 + 1) * (c5 ^ (m + 1 + 1) * c6 ^ (m + 1)))))
        = (c1 * c2 * c3 * c4 * c5 * c6) ^ m *
            (c1 ^ 6 * c2 ^ 5 * c3 ^ 4 * c4 ^ 3 * c5 ^ 2 * c6) := by
          simp only [pow_add, pow_one, mul_pow]
          ring
      _ = 1 ^ m * (-((p + 1) / p) ^ 5) := by rw [hprod1, hprod5]
      _ = -((p + 1) / p) ^ 5 := by rw [one_pow, one_mul]
  change c1 ^ (m + 5 + 1) * (c2 ^ (m + 4 + 1) * (c3 ^ (m + 3 + 1) *
    (c4 ^ (m + 2 + 1) * (c5 ^ (m + 1 + 1) *
      (c6 ^ (m + 1) * hankelDet m (sec2_F6_F1 (p + 1))))))) =
    -((p + 1) / p) ^ 5 * hankelDet m (sec2_F6_F1 (p + 1))
  linear_combination hankelDet m (sec2_F6_F1 (p + 1)) * hpow

/-- The $6$-step shift recursion for $r = 6$: for every $k, m \in \mathbb{N}$ with $p = k + 1$,
$$H_{m+6}(F_1^{(p)}) = -\left(\frac{p+1}{p}\right)^5 H_m(F_1^{(p+1)}).$$ -/
theorem sec2_F6_recursion (k m : ℕ) :
    hankelDet (m + 6) (sec2_F6_F1 ((k : ℚ) + 1)) =
      -((((k : ℚ) + 1) + 1) / ((k : ℚ) + 1)) ^ 5 *
        hankelDet m (sec2_F6_F1 (((k : ℚ) + 1) + 1)) :=
  sec2_F6_recursion_aux k rfl m

/-- General telescoping shift formula for $F_1^{(p)}$ ($r = 6$): for all $n, k, j \in \mathbb{N}$
with $p = k + 1$,
$$H_{6n+j}(F_1^{(p)}) = (-1)^n \left(\frac{p+n}{p}\right)^5 H_j(F_1^{(p+n)}).$$ -/
theorem sec2_F6_shift_general :
    ∀ (n k j : ℕ),
      hankelDet (6 * n + j) (sec2_F6_F1 ((k : ℚ) + 1)) =
        (-1 : ℚ) ^ n * ((((k : ℚ) + 1) + n) / ((k : ℚ) + 1)) ^ 5 *
          hankelDet j (sec2_F6_F1 (((k : ℚ) + 1) + n))
  | 0, k, j => by
    have hp0 : (k : ℚ) + 1 ≠ 0 := by positivity
    simp [div_self hp0]
  | n + 1, k, j => by
    let p : ℚ := (k : ℚ) + 1
    have hp0 : p ≠ 0 := by positivity
    have hp1 : p + 1 ≠ 0 := by positivity
    have hidx : 6 * (n + 1) + j = (6 * n + j) + 6 := by omega
    have hrec := sec2_F6_recursion k (6 * n + j)
    have hih := sec2_F6_shift_general n (k + 1) j
    have hcast : ((k + 1 : ℕ) : ℚ) + 1 = p + 1 := by
      dsimp [p]
      push_cast
      ring
    rw [hcast] at hih
    change hankelDet (6 * (n + 1) + j) (sec2_F6_F1 p) =
      (-1 : ℚ) ^ (n + 1) * ((p + ↑(n + 1)) / p) ^ 5 *
        hankelDet j (sec2_F6_F1 (p + ↑(n + 1)))
    change hankelDet (6 * n + j + 6) (sec2_F6_F1 p) =
      -((p + 1) / p) ^ 5 * hankelDet (6 * n + j) (sec2_F6_F1 (p + 1)) at hrec
    rw [hidx, hrec, hih]
    push_cast
    have hadd : p + 1 + (n : ℚ) = p + ((n : ℚ) + 1) := by ring
    rw [hadd]
    have hmul : ((p + 1) / p) ^ 5 * ((p + ((n : ℚ) + 1)) / (p + 1)) ^ 5 =
        ((p + ((n : ℚ) + 1)) / p) ^ 5 := by
      field_simp [hp0, hp1]
    rw [pow_succ (-1 : ℚ) n]
    linear_combination (-1 : ℚ) ^ n * (-1 : ℚ) *
      hankelDet j (sec2_F6_F1 (p + ((n : ℚ) + 1))) * hmul

/-- Shift identity for $F_1^{(1)}$ ($r = 6$): for all $n, j \in \mathbb{N}$,
$$H_{6n+j}(F_1^{(1)}) = (-1)^n (n + 1)^5 H_j(F_1^{(n+1)}).$$ -/
theorem sec2_F6_shift (n j : ℕ) :
    hankelDet (6 * n + j) (sec2_F6_F1 1) =
      (-1 : ℚ) ^ n * ((n : ℚ) + 1) ^ 5 * hankelDet j (sec2_F6_F1 ((n : ℚ) + 1)) := by
  have h := sec2_F6_shift_general n 0 j
  rw [Nat.cast_zero, zero_add] at h
  have h1 : (1 : ℚ) + (n : ℚ) = (n : ℚ) + 1 := add_comm _ _
  rw [h1, div_one] at h
  exact h

private theorem sec2_F6_initial_values_aux {p : ℚ} (n : ℕ) (hp : p = (n : ℚ) + 1) :
    hankelDet 0 (sec2_F6_F1 p) = 1 ∧
    hankelDet 1 (sec2_F6_F1 p) = (p + 1) * (2 * p + 1) * F6_A1 p / (10 * p) ∧
    hankelDet 2 (sec2_F6_F1 p) = (p + 1) ^ 2 * (2 * p + 1) ^ 2 * F6_A2 p / (45 * p ^ 2) ∧
    hankelDet 3 (sec2_F6_F1 p) = -(p + 1) ^ 3 * (2 * p + 1) ^ 2 * F6_A3 p / (45 * p ^ 3) ∧
    hankelDet 4 (sec2_F6_F1 p) = (p + 1) ^ 4 * (2 * p + 1) * F6_A4 p / (10 * p ^ 4) ∧
    hankelDet 5 (sec2_F6_F1 p) = -((p + 1) / p) ^ 5 := by
  obtain ⟨hp0, hp1, hp2, hA1, hA2, hA3, hA4⟩ := F6_A_ne_zero n hp
  have hs1 : ∀ m : ℕ, hankelDet (m + 1) (sec2_F6_F1 p) =
      ((p + 1) * (2 * p + 1) * F6_A1 p / (10 * p)) ^ (m + 1) * hankelDet m (F6_step2 p) := by
    intro m
    rw [← F6_step1_eq n hp, F6_step1, hankelDet_tauPrev_d0]
  have hs2 : ∀ m : ℕ, hankelDet (m + 1) (F6_step2 p) =
      (20 * F6_A2 p / (9 * F6_A1 p ^ 2)) ^ (m + 1) * hankelDet m (F6_step3 p) := by
    intro m
    rw [F6_step2, hankelDet_tauPrev_d0]
  have hs3 : ∀ m : ℕ, hankelDet (m + 1) (F6_step3 p) =
      (-9 * F6_A1 p * F6_A3 p / (2 * (2 * p + 1) * F6_A2 p ^ 2)) ^ (m + 1) *
        hankelDet m (F6_step4 p) := by
    intro m
    rw [F6_step3, hankelDet_tauPrev_d0]
  have hs4 : ∀ m : ℕ, hankelDet (m + 1) (F6_step4 p) =
      (9 * F6_A2 p * F6_A4 p / (2 * (2 * p + 1) * F6_A3 p ^ 2)) ^ (m + 1) *
        hankelDet m (F6_step5 p) := by
    intro m
    rw [F6_step4, hankelDet_tauPrev_d0]
  have hs5 : ∀ m : ℕ, hankelDet (m + 1) (F6_step5 p) =
      (20 * F6_A3 p / (9 * F6_A4 p ^ 2)) ^ (m + 1) * hankelDet m (F6_step6 p) := by
    intro m
    rw [F6_step5, hankelDet_tauPrev_d0]
  have hp2' : p * 2 + 1 ≠ 0 := by linarith
  refine ⟨hankelDet_zero _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs1 0, hankelDet_zero, pow_one, mul_one]
  · rw [hs1 1, hs2 0, hankelDet_zero, mul_one]
    simp only [Nat.reduceAdd, pow_one]
    field_simp [hp0, hp2, hp2', hA1]
    ring
  · rw [hs1 2, hs2 1, hs3 0, hankelDet_zero, mul_one]
    simp only [Nat.reduceAdd, pow_one]
    field_simp [hp0, hp2, hp2', hA1, hA2]
    ring
  · rw [hs1 3, hs2 2, hs3 1, hs4 0, hankelDet_zero, mul_one]
    simp only [Nat.reduceAdd, pow_one]
    field_simp [hp0, hp2, hp2', hA1, hA2, hA3]
    ring
  · rw [hs1 4, hs2 3, hs3 2, hs4 1, hs5 0, hankelDet_zero, mul_one]
    simp only [Nat.reduceAdd, pow_one]
    field_simp [hp0, hp2, hp2', hA1, hA2, hA3, hA4]
    ring

/-- Initial values $H_0(F_1^{(n+1)}), \dots, H_5(F_1^{(n+1)})$ for $r = 6$. -/
theorem sec2_F6_initial_values (n : ℕ) :
    let p : ℚ := (n : ℚ) + 1
    hankelDet 0 (sec2_F6_F1 p) = 1 ∧
    hankelDet 1 (sec2_F6_F1 p) = (p + 1) * (2 * p + 1) * F6_A1 p / (10 * p) ∧
    hankelDet 2 (sec2_F6_F1 p) = (p + 1) ^ 2 * (2 * p + 1) ^ 2 * F6_A2 p / (45 * p ^ 2) ∧
    hankelDet 3 (sec2_F6_F1 p) = -(p + 1) ^ 3 * (2 * p + 1) ^ 2 * F6_A3 p / (45 * p ^ 3) ∧
    hankelDet 4 (sec2_F6_F1 p) = (p + 1) ^ 4 * (2 * p + 1) * F6_A4 p / (10 * p ^ 4) ∧
    hankelDet 5 (sec2_F6_F1 p) = -((p + 1) / p) ^ 5 :=
  sec2_F6_initial_values_aux n rfl

/-! ### 3. Theorem 2 (`\label{example-F6}`, `main.tex:197-213`) -/

/-- **Theorem 2** over $\mathbb{Q}$ (`\label{example-F6}`, `main.tex:197-213`):
for every $n \in \mathbb{N}$,
* $H_{6n}(F(x, 6)) = (-1)^n (n + 1)^5$
* $H_{6n+1}(F(x, 6)) = (-1)^n (n + 1)^5$
* $H_{6n+2}(F(x, 6)) = (-1)^n \frac{1}{10} (4n + 5)(2n + 3)(4n - 3)(n + 2)(n + 1)^4$
* $H_{6n+3}(F(x, 6)) = (-1)^n \frac{1}{45} (144n^2 + 72n - 155)(n + 2)^2 (2n + 3)^2 (n + 1)^3$
* $H_{6n+4}(F(x, 6)) = (-1)^{n+1} \frac{1}{45} (n + 2)^3 (2n + 3)^2 (144n^2 + 792n + 925)(n + 1)^2$
* $H_{6n+5}(F(x, 6)) = (-1)^n \frac{1}{10} (4n + 15)(4n + 7)(n + 2)^4 (2n + 3)(n + 1)$. -/
theorem theorem2_rat (n : ℕ) :
    hankelDet (6 * n) (motzkinPowSeries ℚ 6) = (-1 : ℚ) ^ n * ((n : ℚ) + 1) ^ 5 ∧
    hankelDet (6 * n + 1) (motzkinPowSeries ℚ 6) = (-1 : ℚ) ^ n * ((n : ℚ) + 1) ^ 5 ∧
    hankelDet (6 * n + 2) (motzkinPowSeries ℚ 6) =
      (-1 : ℚ) ^ n * (1 / 10) *
        (4 * (n : ℚ) + 5) * (2 * (n : ℚ) + 3) * (4 * (n : ℚ) - 3) *
        ((n : ℚ) + 2) * ((n : ℚ) + 1) ^ 4 ∧
    hankelDet (6 * n + 3) (motzkinPowSeries ℚ 6) =
      (-1 : ℚ) ^ n * (1 / 45) *
        (144 * (n : ℚ) ^ 2 + 72 * (n : ℚ) - 155) * ((n : ℚ) + 2) ^ 2 *
        (2 * (n : ℚ) + 3) ^ 2 * ((n : ℚ) + 1) ^ 3 ∧
    hankelDet (6 * n + 4) (motzkinPowSeries ℚ 6) =
      (-1 : ℚ) ^ (n + 1) * (1 / 45) *
        ((n : ℚ) + 2) ^ 3 * (2 * (n : ℚ) + 3) ^ 2 *
        (144 * (n : ℚ) ^ 2 + 792 * (n : ℚ) + 925) * ((n : ℚ) + 1) ^ 2 ∧
    hankelDet (6 * n + 5) (motzkinPowSeries ℚ 6) =
      (-1 : ℚ) ^ n * (1 / 10) *
        (4 * (n : ℚ) + 15) * (4 * (n : ℚ) + 7) *
        ((n : ℚ) + 2) ^ 4 * (2 * (n : ℚ) + 3) * ((n : ℚ) + 1) := by
  obtain ⟨hi0, hi1, hi2, hi3, hi4, hi5⟩ := sec2_F6_initial_values n
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases n with
    | zero => simp
    | succ m =>
      obtain ⟨_, _, _, _, _, hm5⟩ := sec2_F6_initial_values m
      have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
      have hidx : 6 * (m + 1) = (6 * m + 5) + 1 := by omega
      rw [hidx, sec2_F6_eq_G0 (6 * m + 5), sec2_F6_shift m 5, hm5]
      push_cast
      rw [pow_succ (-1 : ℚ) m]
      field_simp [hm1]
  · rw [sec2_F6_eq_G0 (6 * n)]
    have h := sec2_F6_shift n 0
    rw [add_zero] at h
    rw [h, hi0, mul_one]
  · have hidx : 6 * n + 2 = (6 * n + 1) + 1 := by omega
    rw [hidx, sec2_F6_eq_G0 (6 * n + 1), sec2_F6_shift n 1, hi1]
    dsimp [F6_A1]
    field_simp [hn1]
    ring
  · have hidx : 6 * n + 3 = (6 * n + 2) + 1 := by omega
    rw [hidx, sec2_F6_eq_G0 (6 * n + 2), sec2_F6_shift n 2, hi2]
    dsimp [F6_A2]
    field_simp [hn1]
    ring
  · have hidx : 6 * n + 4 = (6 * n + 3) + 1 := by omega
    rw [hidx, sec2_F6_eq_G0 (6 * n + 3), sec2_F6_shift n 3, hi3, pow_succ (-1 : ℚ) n]
    dsimp [F6_A3]
    field_simp [hn1]
    ring
  · have hidx : 6 * n + 5 = (6 * n + 4) + 1 := by omega
    rw [hidx, sec2_F6_eq_G0 (6 * n + 4), sec2_F6_shift n 4, hi4]
    dsimp [F6_A4]
    field_simp [hn1]
    ring

/-- Denominator-cleared **Theorem 2** (`\label{example-F6}`, `main.tex:197-213`) valid over any
commutative ring $R$. -/
theorem theorem2 (R : Type*) [CommRing R] (n : ℕ) :
    hankelDet (6 * n) (motzkinPowSeries R 6) = (-1 : R) ^ n * ((n : R) + 1) ^ 5 ∧
    hankelDet (6 * n + 1) (motzkinPowSeries R 6) = (-1 : R) ^ n * ((n : R) + 1) ^ 5 ∧
    10 * hankelDet (6 * n + 2) (motzkinPowSeries R 6) =
      (-1 : R) ^ n *
        (4 * (n : R) + 5) * (2 * (n : R) + 3) * (4 * (n : R) - 3) *
        ((n : R) + 2) * ((n : R) + 1) ^ 4 ∧
    45 * hankelDet (6 * n + 3) (motzkinPowSeries R 6) =
      (-1 : R) ^ n *
        (144 * (n : R) ^ 2 + 72 * (n : R) - 155) * ((n : R) + 2) ^ 2 *
        (2 * (n : R) + 3) ^ 2 * ((n : R) + 1) ^ 3 ∧
    45 * hankelDet (6 * n + 4) (motzkinPowSeries R 6) =
      (-1 : R) ^ (n + 1) *
        ((n : R) + 2) ^ 3 * (2 * (n : R) + 3) ^ 2 *
        (144 * (n : R) ^ 2 + 792 * (n : R) + 925) * ((n : R) + 1) ^ 2 ∧
    10 * hankelDet (6 * n + 5) (motzkinPowSeries R 6) =
      (-1 : R) ^ n *
        (4 * (n : R) + 15) * (4 * (n : R) + 7) *
        ((n : R) + 2) ^ 4 * (2 * (n : R) + 3) * ((n : R) + 1) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := theorem2_rat n
  have hZ0 : hankelDet (6 * n) (motzkinPowSeries ℤ 6) = (-1 : ℤ) ^ n * ((n : ℤ) + 1) ^ 5 := by
    apply Int.cast_injective (α := ℚ)
    have hmap := map_hankelDet_motzkinPowSeries (Int.castRingHom ℚ) 6 (6 * n)
    simpa [h0] using hmap
  have hZ1 : hankelDet (6 * n + 1) (motzkinPowSeries ℤ 6) = (-1 : ℤ) ^ n * ((n : ℤ) + 1) ^ 5 := by
    apply Int.cast_injective (α := ℚ)
    have hmap := map_hankelDet_motzkinPowSeries (Int.castRingHom ℚ) 6 (6 * n + 1)
    simpa [h1] using hmap
  have hZ2 : 10 * hankelDet (6 * n + 2) (motzkinPowSeries ℤ 6) =
      (-1 : ℤ) ^ n *
        (4 * (n : ℤ) + 5) * (2 * (n : ℤ) + 3) * (4 * (n : ℤ) - 3) *
        ((n : ℤ) + 2) * ((n : ℤ) + 1) ^ 4 := by
    apply Int.cast_injective (α := ℚ)
    have hmap := map_hankelDet_motzkinPowSeries (Int.castRingHom ℚ) 6 (6 * n + 2)
    push_cast
    change (10 : ℚ) * (Int.castRingHom ℚ) (hankelDet (6 * n + 2) (motzkinPowSeries ℤ 6)) = _
    rw [hmap, h2]
    ring
  have hZ3 : 45 * hankelDet (6 * n + 3) (motzkinPowSeries ℤ 6) =
      (-1 : ℤ) ^ n *
        (144 * (n : ℤ) ^ 2 + 72 * (n : ℤ) - 155) * ((n : ℤ) + 2) ^ 2 *
        (2 * (n : ℤ) + 3) ^ 2 * ((n : ℤ) + 1) ^ 3 := by
    apply Int.cast_injective (α := ℚ)
    have hmap := map_hankelDet_motzkinPowSeries (Int.castRingHom ℚ) 6 (6 * n + 3)
    push_cast
    change (45 : ℚ) * (Int.castRingHom ℚ) (hankelDet (6 * n + 3) (motzkinPowSeries ℤ 6)) = _
    rw [hmap, h3]
    ring
  have hZ4 : 45 * hankelDet (6 * n + 4) (motzkinPowSeries ℤ 6) =
      (-1 : ℤ) ^ (n + 1) *
        ((n : ℤ) + 2) ^ 3 * (2 * (n : ℤ) + 3) ^ 2 *
        (144 * (n : ℤ) ^ 2 + 792 * (n : ℤ) + 925) * ((n : ℤ) + 1) ^ 2 := by
    apply Int.cast_injective (α := ℚ)
    have hmap := map_hankelDet_motzkinPowSeries (Int.castRingHom ℚ) 6 (6 * n + 4)
    push_cast
    change (45 : ℚ) * (Int.castRingHom ℚ) (hankelDet (6 * n + 4) (motzkinPowSeries ℤ 6)) = _
    rw [hmap, h4]
    ring
  have hZ5 : 10 * hankelDet (6 * n + 5) (motzkinPowSeries ℤ 6) =
      (-1 : ℤ) ^ n *
        (4 * (n : ℤ) + 15) * (4 * (n : ℤ) + 7) *
        ((n : ℤ) + 2) ^ 4 * (2 * (n : ℤ) + 3) * ((n : ℤ) + 1) := by
    apply Int.cast_injective (α := ℚ)
    have hmap := map_hankelDet_motzkinPowSeries (Int.castRingHom ℚ) 6 (6 * n + 5)
    push_cast
    change (10 : ℚ) * (Int.castRingHom ℚ) (hankelDet (6 * n + 5) (motzkinPowSeries ℤ 6)) = _
    rw [hmap, h5]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_hankelDet_motzkinPowSeries (Int.castRingHom R) 6 (6 * n), hZ0]
    simp
  · rw [← map_hankelDet_motzkinPowSeries (Int.castRingHom R) 6 (6 * n + 1), hZ1]
    simp
  · rw [← map_hankelDet_motzkinPowSeries (Int.castRingHom R) 6 (6 * n + 2)]
    have h := congr_arg (Int.castRingHom R) hZ2
    simpa using h
  · rw [← map_hankelDet_motzkinPowSeries (Int.castRingHom R) 6 (6 * n + 3)]
    have h := congr_arg (Int.castRingHom R) hZ3
    simpa using h
  · rw [← map_hankelDet_motzkinPowSeries (Int.castRingHom R) 6 (6 * n + 4)]
    have h := congr_arg (Int.castRingHom R) hZ4
    simpa using h
  · rw [← map_hankelDet_motzkinPowSeries (Int.castRingHom R) 6 (6 * n + 5)]
    have h := congr_arg (Int.castRingHom R) hZ5
    simpa using h

/-! ### 4. Conjecture 3 (`main.tex:215-222`) -/

/-- Exact cancellation identity for $r = 6$ in Conjecture 3 (`main.tex:219-221`):
for every $n \ge 1$,
$$H_{6n+2}(F(x, 6)) + H_{6n-1}(F(x, 6)) = (-1)^{n+1} \cdot 9 (n + 1)^5.$$ -/
theorem hankelDet_motzkinPowSeries_six_add_two_add_sub_one {n : ℕ} (hn : 1 ≤ n) :
    hankelDet (6 * n + 2) (motzkinPowSeries ℚ 6) +
      hankelDet (6 * n - 1) (motzkinPowSeries ℚ 6) =
    (-1 : ℚ) ^ (n + 1) * 9 * ((n : ℚ) + 1) ^ 5 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hidx : 6 * (m + 1) - 1 = 6 * m + 5 := by omega
  rw [hidx, (theorem2_rat (m + 1)).2.2.1, (theorem2_rat m).2.2.2.2.2]
  push_cast
  rw [pow_succ (-1 : ℚ) (m + 1), pow_succ (-1 : ℚ) m]
  ring

/-- Sign-corrected formulation of **Conjecture 3** (`main.tex:193, 215-222`) for $r \ge 3$ with
$r \equiv 0 \pmod 3$: for all $n \in \mathbb{N}$,
$$H_{rn}(F(x, r)) = H_{rn+1}(F(x, r)) = (-1)^n (n + 1)^{r-1},$$
and for all $n \ge 1$, there exists $\alpha_n \in \mathbb{Q}$ with
$|\alpha_n| = \frac{1}{18} r (r - 3)$ such that
$$H_{rn+2}(F(x, r)) + H_{rn-1}(F(x, r)) = 3^2 \alpha_n (n + 1)^{r-1}.$$ -/
def Conjecture3SignCorrected (r : ℕ) : Prop :=
  3 ≤ r → r % 3 = 0 →
    (∀ n : ℕ,
      hankelDet (r * n) (motzkinPowSeries ℚ r) = (-1 : ℚ) ^ n * ((n : ℚ) + 1) ^ (r - 1) ∧
      hankelDet (r * n + 1) (motzkinPowSeries ℚ r) = (-1 : ℚ) ^ n * ((n : ℚ) + 1) ^ (r - 1)) ∧
    (∀ n : ℕ, 1 ≤ n →
      ∃ α : ℚ, |α| = (1 / 18 : ℚ) * (r : ℚ) * ((r : ℚ) - 3) ∧
        hankelDet (r * n + 2) (motzkinPowSeries ℚ r) +
          hankelDet (r * n - 1) (motzkinPowSeries ℚ r) =
        (3 : ℚ) ^ 2 * α * ((n : ℚ) + 1) ^ (r - 1))

/-- Definitional expansion of `Conjecture3SignCorrected`. -/
theorem conjecture3SignCorrected_def (r : ℕ) :
    Conjecture3SignCorrected r ↔
      (3 ≤ r → r % 3 = 0 →
        (∀ n : ℕ,
          hankelDet (r * n) (motzkinPowSeries ℚ r) = (-1 : ℚ) ^ n * ((n : ℚ) + 1) ^ (r - 1) ∧
          hankelDet (r * n + 1) (motzkinPowSeries ℚ r) =
            (-1 : ℚ) ^ n * ((n : ℚ) + 1) ^ (r - 1)) ∧
        (∀ n : ℕ, 1 ≤ n →
          ∃ α : ℚ, |α| = (1 / 18 : ℚ) * (r : ℚ) * ((r : ℚ) - 3) ∧
            hankelDet (r * n + 2) (motzkinPowSeries ℚ r) +
              hankelDet (r * n - 1) (motzkinPowSeries ℚ r) =
            (3 : ℚ) ^ 2 * α * ((n : ℚ) + 1) ^ (r - 1))) := by
  rfl

/-- **Conjecture 3** (`Conjecture3SignCorrected`) holds for $r = 3$, proved from Theorem 1,
Part 2 (`theorem1_part2_rat`). -/
theorem conjecture3SignCorrected_three : Conjecture3SignCorrected 3 := by
  intro _ _
  refine ⟨?_, ?_⟩
  · intro n
    exact ⟨(theorem1_part2_rat n).1, (theorem1_part2_rat n).2.1⟩
  · intro n hn
    refine ⟨0, by norm_num, ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hidx : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
    rw [hidx, (theorem1_part2_rat (m + 1)).2.2, (theorem1_part2_rat m).2.2]
    ring

/-- **Conjecture 3** (`Conjecture3SignCorrected`) holds for $r = 6$, proved from Theorem 2
(`theorem2_rat` and `hankelDet_motzkinPowSeries_six_add_two_add_sub_one`) with
$\alpha_n = (-1)^{n+1}$. -/
theorem conjecture3SignCorrected_six : Conjecture3SignCorrected 6 := by
  intro _ _
  refine ⟨?_, ?_⟩
  · intro n
    exact ⟨(theorem2_rat n).1, (theorem2_rat n).2.1⟩
  · intro n hn
    refine ⟨(-1 : ℚ) ^ (n + 1), ?_, ?_⟩
    · rw [abs_pow, abs_neg, abs_one, one_pow]
      norm_num
    · rw [hankelDet_motzkinPowSeries_six_add_two_add_sub_one hn]
      ring

/-- Literal constant-$\alpha$ formulation of **Conjecture 3** (`main.tex:193, 215-222`) for
$r \ge 3$ with $r \equiv 0 \pmod 3$, where a single $n$-independent constant $\alpha \in \mathbb{Q}$
with $|\alpha| = \frac{1}{18} r (r - 3)$ is required to satisfy
$H_{rn+2}(F(x, r)) + H_{rn-1}(F(x, r)) = 3^2 \alpha (n + 1)^{r-1}$ for all $n \ge 1$ without an
alternating $(-1)^{n+1}$ factor. -/
def Conjecture3ConstantAlpha (r : ℕ) : Prop :=
  3 ≤ r → r % 3 = 0 →
    ∃ α : ℚ, |α| = (1 / 18 : ℚ) * (r : ℚ) * ((r : ℚ) - 3) ∧
      (∀ n : ℕ,
        hankelDet (r * n) (motzkinPowSeries ℚ r) = (-1 : ℚ) ^ n * ((n : ℚ) + 1) ^ (r - 1) ∧
        hankelDet (r * n + 1) (motzkinPowSeries ℚ r) = (-1 : ℚ) ^ n * ((n : ℚ) + 1) ^ (r - 1)) ∧
      (∀ n : ℕ, 1 ≤ n →
        hankelDet (r * n + 2) (motzkinPowSeries ℚ r) +
          hankelDet (r * n - 1) (motzkinPowSeries ℚ r) =
        (3 : ℚ) ^ 2 * α * ((n : ℚ) + 1) ^ (r - 1))

/-- Definitional expansion of `Conjecture3ConstantAlpha`. -/
theorem conjecture3ConstantAlpha_def (r : ℕ) :
    Conjecture3ConstantAlpha r ↔
      (3 ≤ r → r % 3 = 0 →
        ∃ α : ℚ, |α| = (1 / 18 : ℚ) * (r : ℚ) * ((r : ℚ) - 3) ∧
          (∀ n : ℕ,
            hankelDet (r * n) (motzkinPowSeries ℚ r) = (-1 : ℚ) ^ n * ((n : ℚ) + 1) ^ (r - 1) ∧
            hankelDet (r * n + 1) (motzkinPowSeries ℚ r) =
              (-1 : ℚ) ^ n * ((n : ℚ) + 1) ^ (r - 1)) ∧
          (∀ n : ℕ, 1 ≤ n →
            hankelDet (r * n + 2) (motzkinPowSeries ℚ r) +
              hankelDet (r * n - 1) (motzkinPowSeries ℚ r) =
            (3 : ℚ) ^ 2 * α * ((n : ℚ) + 1) ^ (r - 1))) := by
  rfl

/-- The literal constant-$\alpha$ formulation `Conjecture3ConstantAlpha` holds for $r = 3$
(with $\alpha = 0$). -/
theorem conjecture3ConstantAlpha_three : Conjecture3ConstantAlpha 3 := by
  intro _ _
  refine ⟨0, by norm_num, ?_, ?_⟩
  · intro n
    exact ⟨(theorem1_part2_rat n).1, (theorem1_part2_rat n).2.1⟩
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hidx : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
    rw [hidx, (theorem1_part2_rat (m + 1)).2.2, (theorem1_part2_rat m).2.2]
    ring

/-- The literal constant-$\alpha$ formulation `Conjecture3ConstantAlpha` is false at $r = 6$
because $H_{6n+2}(F(x, 6)) + H_{6n-1}(F(x, 6)) = (-1)^{n+1} \cdot 9 (n + 1)^5$ requires
$\alpha = +1$ at $n = 1$ ($288 = 9 \alpha \cdot 2^5$) and $\alpha = -1$ at $n = 2$
($-2187 = 9 \alpha \cdot 3^5$). -/
theorem not_conjecture3ConstantAlpha_six : ¬ Conjecture3ConstantAlpha 6 := by
  intro h
  obtain ⟨α, _, _, hsum⟩ := h (by decide) (by decide)
  have h1 := hsum 1 (by decide)
  have h2 := hsum 2 (by decide)
  rw [hankelDet_motzkinPowSeries_six_add_two_add_sub_one (n := 1) (by decide)] at h1
  rw [hankelDet_motzkinPowSeries_six_add_two_add_sub_one (n := 2) (by decide)] at h2
  norm_num at h1 h2
  linarith

end Papers.arxiv_2502_21050

end
