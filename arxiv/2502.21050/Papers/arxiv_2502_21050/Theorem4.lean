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

public import Papers.arxiv_2502_21050.SulankeXin
public import Papers.arxiv_2502_21050.Theorem1

/-!
# Theorem 4 ($r = 4$) and Section 3.2

This module formalizes Section 3.2 and Theorem 4 (`\label{example-F4}`, `main.tex:227-240,
429-485`) of Wang and Zhang, *Hankel determinants for convolution powers of Motzkin numbers*
(`arXiv:2502.21050v1`).

For $F(x, 4) = M(x)^4$, the Sulanke–Xin quadratic transformation produces a shifted-periodic
chain of order $10$ with Hankel shift $12$ and checkpoints
* $F_1^{(p)}(x) = (32p^2 - 52p + 18) + (4 - 8p) x + x^2 + x^6 F(x, 4)$,
* $F_5^{(p)}(x) = -4p(8p - 3) - 8px + x^6 F(x, 4)$,
* $F_8^{(p)}(x) = \frac{8p+3}{16p} + \frac{1}{8p} x + x^4 F(x, 4)$.

## Errata note (Theorem 4, `main.tex:235`)

In the compiled theorem statement (`main.tex:235`), the authors wrote
`H_{12n+7}(F(x,4)) = H_{12n+10}(F(x,4)) = -64(n+1)^2`, whereas Section 3.2 (`main.tex:478-480`)
correctly derives $H_6(F_1^{(n+1)}) = +64(n+1)^2$ and $H_9(F_1^{(n+1)}) = -64(n+1)^2$, giving
$H_{12n+7}(F(x, 4)) = +64(n+1)^2$ and $H_{12n+10}(F(x, 4)) = -64(n+1)^2$. We prove the sharp
repaired Theorem 4 (`theorem4`) for every commutative ring $R$ and all $n \in \mathbb{N}$,
together with a disproof (`not_theorem4_literal_compiled`) of the literal line-235 sign typo.
-/

namespace Papers.arxiv_2502_21050

open PowerSeries

private lemma C_mul_C_q (a b : ℚ) :
    PowerSeries.C a * PowerSeries.C b = PowerSeries.C (a * b) :=
  (map_mul _ a b).symm

private lemma C_add_C_q (a b : ℚ) :
    PowerSeries.C a + PowerSeries.C b = PowerSeries.C (a + b) :=
  (map_add _ a b).symm

private lemma C_sub_C_q (a b : ℚ) :
    PowerSeries.C a - PowerSeries.C b = PowerSeries.C (a - b) :=
  (map_sub _ a b).symm

public section

/-! ### Section 3.2 checkpoint series and functional equation for $r = 4$ -/

/-- The Section 3.2 checkpoint series
$F_1^{(p)}(x) = (32p^2 - 52p + 18) + (4 - 8p) x + x^2 + x^6 F(x, 4)$ over $\mathbb{Q}$. -/
noncomputable def sec3_F4_F1 (p : ℚ) : ℚ⟦X⟧ :=
  PowerSeries.C (32 * p ^ 2 - 52 * p + 18) + PowerSeries.C (4 - 8 * p) * PowerSeries.X +
    PowerSeries.X ^ 2 + PowerSeries.X ^ 6 * motzkinPowSeries ℚ 4

/-- The intermediate checkpoint
$F_5^{(p)}(x) = -4p(8p - 3) - 8px + x^6 F(x, 4)$ over $\mathbb{Q}$. -/
noncomputable def sec3_F4_F5 (p : ℚ) : ℚ⟦X⟧ :=
  PowerSeries.C (-4 * p * (8 * p - 3)) + PowerSeries.C (-8 * p) * PowerSeries.X +
    PowerSeries.X ^ 6 * motzkinPowSeries ℚ 4

/-- The intermediate checkpoint
$F_8^{(p)}(x) = \frac{8p+3}{16p} + \frac{1}{8p} x + x^4 F(x, 4)$ over $\mathbb{Q}$. -/
noncomputable def sec3_F4_F8 (p : ℚ) : ℚ⟦X⟧ :=
  PowerSeries.C ((8 * p + 3) / (16 * p)) + PowerSeries.C (1 / (8 * p)) * PowerSeries.X +
    PowerSeries.X ^ 4 * motzkinPowSeries ℚ 4

/-- Section 3.2 quadratic functional equation for $F_1^{(p)}$ (`main.tex:452-455`):
$$F_1^{(p)} \bigl(x^2 F_1^{(p)} - x^4 + (16p-12)x^3 + (-64p^2+104p-38)x^2 + 4x - 1\bigr)
  = -\bigl(x^6 + (-8p+8)x^5 + \cdots + 32p^2 - 52p + 18\bigr).$$ -/
theorem sec3_F4_F1_functional_eq (p : ℚ) :
    sec3_F4_F1 p *
        (PowerSeries.X ^ 2 * sec3_F4_F1 p - PowerSeries.X ^ 4 +
          PowerSeries.C (16 * p - 12) * PowerSeries.X ^ 3 +
          PowerSeries.C (-64 * p ^ 2 + 104 * p - 38) * PowerSeries.X ^ 2 +
          4 * PowerSeries.X - 1) =
      -(PowerSeries.X ^ 6 + PowerSeries.C (-8 * p + 8) * PowerSeries.X ^ 5 +
        PowerSeries.C (96 * p ^ 2 - 148 * p + 52) * PowerSeries.X ^ 4 +
        PowerSeries.C (-512 * p ^ 3 + 1216 * p ^ 2 - 928 * p + 220) * PowerSeries.X ^ 3 +
        PowerSeries.C (1024 * p ^ 4 - 3328 * p ^ 3 + 3920 * p ^ 2 - 1944 * p + 345) *
          PowerSeries.X ^ 2 +
        PowerSeries.C (-128 * p ^ 2 + 200 * p - 68) * PowerSeries.X +
        PowerSeries.C (32 * p ^ 2 - 52 * p + 18)) := by
  have hF4 := motzkinPowSeries_functional_eq_four ℚ
  have hC := C_mul_C_q
  have hCadd := C_add_C_q
  have hCsub := C_sub_C_q
  have hsq : PowerSeries.X ^ 8 * motzkinPowSeries ℚ 4 * motzkinPowSeries ℚ 4 =
      (1 - 4 * PowerSeries.X + 2 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 -
        PowerSeries.X ^ 4) * motzkinPowSeries ℚ 4 - 1 := by
    linear_combination -hF4
  have hF0_1 : PowerSeries.C (4 : ℚ) = (4 : ℚ⟦X⟧) := map_ofNat _ 4
  have hF0_2 : PowerSeries.C (2 : ℚ) = (2 : ℚ⟦X⟧) := map_ofNat _ 2
  have hF0_1' : PowerSeries.C (1 : ℚ) = (1 : ℚ⟦X⟧) := map_one _
  have hc0 : (32 * p ^ 2 - 52 * p + 18) * (-1) = -(32 * p ^ 2 - 52 * p + 18) := by ring
  have hc1 : (32 * p ^ 2 - 52 * p + 18) * 4 + (4 - 8 * p) * (-1) =
      -(-128 * p ^ 2 + 200 * p - 68) := by ring
  have hc2 : (32 * p ^ 2 - 52 * p + 18) * (-64 * p ^ 2 + 104 * p - 38 +
        (32 * p ^ 2 - 52 * p + 18)) + (4 - 8 * p) * 4 - 1 =
      -(1024 * p ^ 4 - 3328 * p ^ 3 + 3920 * p ^ 2 - 1944 * p + 345) := by ring
  have hc3 : (32 * p ^ 2 - 52 * p + 18) * (16 * p - 12 + (4 - 8 * p)) +
        (4 - 8 * p) * (-64 * p ^ 2 + 104 * p - 38 + (32 * p ^ 2 - 52 * p + 18)) + 4 =
      -(-512 * p ^ 3 + 1216 * p ^ 2 - 928 * p + 220) := by ring
  have hc4 : (4 - 8 * p) * (16 * p - 12 + (4 - 8 * p)) +
        (-64 * p ^ 2 + 104 * p - 38 + (32 * p ^ 2 - 52 * p + 18)) =
      -(96 * p ^ 2 - 148 * p + 52) := by ring
  have hc5 : 16 * p - 12 + (4 - 8 * p) = -(-8 * p + 8) := by ring
  have hF_2 : (-64 * p ^ 2 + 104 * p - 38) + 2 * (32 * p ^ 2 - 52 * p + 18) + 2 = 0 := by ring
  have hF_3 : (16 * p - 12) + 2 * (4 - 8 * p) + 4 = 0 := by ring
  dsimp [sec3_F4_F1]
  set F₀ := motzkinPowSeries ℚ 4
  set P0 := PowerSeries.C (32 * p ^ 2 - 52 * p + 18)
  set P1 := PowerSeries.C (4 - 8 * p)
  set Q2 := PowerSeries.C (-64 * p ^ 2 + 104 * p - 38)
  set Q3 := PowerSeries.C (16 * p - 12)
  have hexp :
      (P0 + P1 * PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 6 * F₀) *
          (PowerSeries.X ^ 2 *
              (P0 + P1 * PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 6 * F₀) -
            PowerSeries.X ^ 4 + Q3 * PowerSeries.X ^ 3 + Q2 * PowerSeries.X ^ 2 +
            4 * PowerSeries.X - 1) =
        P0 * (-1) + (P0 * 4 + P1 * (-1)) * PowerSeries.X +
          (P0 * (Q2 + P0) + P1 * 4 - 1) * PowerSeries.X ^ 2 +
          (P0 * (Q3 + P1) + P1 * (Q2 + P0) + 4) * PowerSeries.X ^ 3 +
          (P1 * (Q3 + P1) + (Q2 + P0)) * PowerSeries.X ^ 4 +
          (Q3 + P1) * PowerSeries.X ^ 5 - PowerSeries.X ^ 6 +
          ((Q2 + 2 * P0 + 2) * PowerSeries.X ^ 8 +
            (Q3 + 2 * P1 + 4) * PowerSeries.X ^ 9) * F₀ +
          PowerSeries.X ^ 6 *
            (PowerSeries.X ^ 8 * F₀ * F₀ -
              ((1 - 4 * PowerSeries.X + 2 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 -
                PowerSeries.X ^ 4) * F₀ - 1)) := by ring
  rw [hexp, hsq, sub_self, mul_zero, add_zero]
  have hZ8 : Q2 + 2 * P0 + 2 = 0 := by
    dsimp [Q2, P0]
    rw [← hF0_2, hC, hCadd, hCadd]
    have : -64 * p ^ 2 + 104 * p - 38 + 2 * (32 * p ^ 2 - 52 * p + 18) + 2 = 0 := hF_2
    rw [this, map_zero]
  have hZ9 : Q3 + 2 * P1 + 4 = 0 := by
    dsimp [Q3, P1]
    rw [← hF0_2, ← hF0_1, hC, hCadd, hCadd]
    have : 16 * p - 12 + 2 * (4 - 8 * p) + 4 = 0 := hF_3
    rw [this, map_zero]
  rw [hZ8, hZ9, zero_mul, zero_mul, add_zero, zero_mul, add_zero]
  have hr0 : P0 * (-1) = -PowerSeries.C (32 * p ^ 2 - 52 * p + 18) := by dsimp [P0]; ring
  have hr1 : P0 * 4 + P1 * (-1) = -PowerSeries.C (-128 * p ^ 2 + 200 * p - 68) := by
    dsimp [P0, P1]
    rw [← hF0_1, ← hF0_1', ← map_neg, hC, hC, hCadd, hc1, map_neg]
  have hr2 : P0 * (Q2 + P0) + P1 * 4 - 1 =
      -PowerSeries.C (1024 * p ^ 4 - 3328 * p ^ 3 + 3920 * p ^ 2 - 1944 * p + 345) := by
    dsimp [P0, P1, Q2]
    rw [← hF0_1, ← hF0_1', hCadd, hC, hC, hCadd, hCsub, hc2, map_neg]
  have hr3 : P0 * (Q3 + P1) + P1 * (Q2 + P0) + 4 =
      -PowerSeries.C (-512 * p ^ 3 + 1216 * p ^ 2 - 928 * p + 220) := by
    dsimp [P0, P1, Q2, Q3]
    rw [← hF0_1, hCadd, hCadd, hC, hC, hCadd, hCadd, hc3, map_neg]
  have hr4 : P1 * (Q3 + P1) + (Q2 + P0) = -PowerSeries.C (96 * p ^ 2 - 148 * p + 52) := by
    dsimp [P0, P1, Q2, Q3]
    rw [hCadd, hCadd, hC, hCadd, hc4, map_neg]
  have hr5 : Q3 + P1 = -PowerSeries.C (-8 * p + 8) := by
    dsimp [P1, Q3]
    rw [hCadd, hc5, map_neg]
  rw [hr0, hr1, hr2, hr3, hr4, hr5]
  ring

/-- Initial $\tau$-step for $r = 4$ (`\eqref{e-4G0}`, `main.tex:448`):
$H_{m+1}(F(x, 4)) = H_m(F_1^{(1)})$. -/
theorem sec3_eq_4G0 (m : ℕ) :
    hankelDet (m + 1) (motzkinPowSeries ℚ 4) = hankelDet m (sec3_F4_F1 1) := by
  have hstep : motzkinPowSeries ℚ 4 =
      tauPrev 0 1 (1 + PowerSeries.C (-4 : ℚ) * PowerSeries.X) (sec3_F4_F1 1) := by
    have hF4 := motzkinPowSeries_functional_eq_four ℚ
    have hmul : motzkinPowSeries ℚ 4 *
        (1 + PowerSeries.C (-4 : ℚ) * PowerSeries.X -
          PowerSeries.X ^ (0 + 2) * sec3_F4_F1 1) =
        PowerSeries.C (1 : ℚ) * PowerSeries.X ^ 0 := by
      dsimp [sec3_F4_F1]
      have hc2p : PowerSeries.C (2 : ℚ) = (2 : ℚ⟦X⟧) := map_ofNat _ 2
      have hc4p : PowerSeries.C (4 : ℚ) = (4 : ℚ⟦X⟧) := map_ofNat _ 4
      have hc0 : PowerSeries.C (32 * (1 : ℚ) ^ 2 - 52 * 1 + 18) = (-2 : ℚ⟦X⟧) := by
        rw [← hc2p, ← map_neg]; congr 1; norm_num
      have hc1 : PowerSeries.C (4 - 8 * (1 : ℚ)) = (-4 : ℚ⟦X⟧) := by
        rw [← hc4p, ← map_neg]; congr 1; norm_num
      have hc4 : PowerSeries.C (-4 : ℚ) = (-4 : ℚ⟦X⟧) := by rw [← hc4p, ← map_neg]
      rw [hc0, hc1, hc4, map_one, pow_zero, mul_one]
      linear_combination hF4
    have hraw := tauPrev_mul_denom 0 (1 : ℚ)
      (uL := 1 + PowerSeries.C (-4 : ℚ) * PowerSeries.X)
      (G := sec3_F4_F1 1) (D_next := 1) (N_next := sec3_F4_F1 1) (by simp) (mul_one _)
    rw [mul_one, mul_one] at hraw
    exact eq_of_mul_eq_of_constantCoeff_eq_one (by simp) hmul hraw
  rw [hstep, hankelDet_tauPrev_d0, one_pow, one_mul]

/-! ### Non-vanishing of the $r = 4$ step denominators -/

private lemma F4_denoms_ne_zero {p : ℚ} (k : ℕ) (hp : p = (k : ℚ) + 1) :
    p ≠ 0 ∧ 2 * p - 1 ≠ 0 ∧ 8 * p - 9 ≠ 0 ∧ 8 * p - 3 ≠ 0 ∧
      8 * p + 1 ≠ 0 ∧ 8 * p + 3 ≠ 0 := by
  have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
  refine ⟨by linarith, by linarith, ?_, by linarith, by linarith, by linarith⟩
  intro h
  have h1 : 8 * (k : ℚ) = 1 := by linarith
  have h2 : (8 * k : ℕ) = 1 := by exact_mod_cast h1
  omega

/-! ### Segment C (steps 8–10): $F_8^{(p)} \to F_9^{(p)} \to F_{10}^{(p)} \to F_1^{(p+1)}$ -/

private noncomputable def F4_step10 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (-4 * p * (8 * p + 3)) (1 + PowerSeries.C (-4 : ℚ) * PowerSeries.X)
    (sec3_F4_F1 (p + 1))

private noncomputable def F4_step9 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (-4 / (8 * p + 3) ^ 2) (1 + PowerSeries.C (2 / (8 * p + 3)) * PowerSeries.X)
    (F4_step10 p)

private noncomputable def F4_step8 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 ((8 * p + 3) / (16 * p)) (1 + PowerSeries.C (-2 / (8 * p + 3)) * PowerSeries.X)
    (F4_step9 p)

private theorem F4_step8_eq {p : ℚ} (k : ℕ) (hp : p = (k : ℚ) + 1) :
    F4_step8 p = sec3_F4_F8 p := by
  obtain ⟨hp0, _, _, _, _, hp83⟩ := F4_denoms_ne_zero k hp
  let F₀ := motzkinPowSeries ℚ 4
  have hF4 := motzkinPowSeries_functional_eq_four ℚ
  let c10 : ℚ := -4 * p * (8 * p + 3)
  let c9 : ℚ := -4 / (8 * p + 3) ^ 2
  let c8 : ℚ := (8 * p + 3) / (16 * p)
  let b9 : ℚ := 2 / (8 * p + 3)
  let b8 : ℚ := -2 / (8 * p + 3)
  let D10 : ℚ⟦X⟧ :=
    1 + (PowerSeries.C (-4 * p * (8 * p + 3)) * PowerSeries.X ^ 2 +
      PowerSeries.C (8 * p) * PowerSeries.X ^ 3) * F₀
  let N10 : ℚ⟦X⟧ := PowerSeries.C c10 * F₀
  have h10 : F4_step10 p * D10 = N10 := by
    have hraw := tauPrev_mul_denom 0 c10 (uL := 1 + PowerSeries.C (-4 : ℚ) * PowerSeries.X)
      (G := sec3_F4_F1 (p + 1)) (D_next := 1) (N_next := sec3_F4_F1 (p + 1))
      (by simp) (mul_one _)
    change F4_step10 p * ((1 + PowerSeries.C (-4 : ℚ) * PowerSeries.X) * 1 -
      PowerSeries.X ^ (0 + 2) * sec3_F4_F1 (p + 1)) =
      PowerSeries.C c10 * PowerSeries.X ^ 0 * 1 at hraw
    have hmulF0 :
        F₀ * ((1 + PowerSeries.C (-4 : ℚ) * PowerSeries.X) * 1 -
          PowerSeries.X ^ (0 + 2) * sec3_F4_F1 (p + 1)) = D10 := by
      dsimp [D10, sec3_F4_F1, F₀]
      have hc0 : PowerSeries.C (-4 * p * (8 * p + 3)) =
          -2 - PowerSeries.C (32 * (p + 1) ^ 2 - 52 * (p + 1) + 18) := by
        rw [← map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 2, ← map_neg, ← map_sub]
        congr 1; ring
      have hc1 : PowerSeries.C (8 * p) = -4 - PowerSeries.C (4 - 8 * (p + 1)) := by
        rw [← map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 4, ← map_neg, ← map_sub]
        congr 1; ring
      have hc4 : PowerSeries.C (-4 : ℚ) = (-4 : ℚ⟦X⟧) := by rw [map_neg, map_ofNat]
      rw [hc0, hc1, hc4]
      linear_combination hF4
    calc
      F4_step10 p * D10
        = F₀ * (F4_step10 p * ((1 + PowerSeries.C (-4 : ℚ) * PowerSeries.X) * 1 -
            PowerSeries.X ^ (0 + 2) * sec3_F4_F1 (p + 1))) := by rw [← hmulF0]; ring
      _ = F₀ * (PowerSeries.C c10 * PowerSeries.X ^ 0 * 1) := by rw [hraw]
      _ = N10 := by dsimp [N10]; ring
  let D9 : ℚ⟦X⟧ :=
    1 + PowerSeries.C (2 / (8 * p + 3)) * PowerSeries.X +
      PowerSeries.C (16 * p / (8 * p + 3)) * PowerSeries.X ^ 4 * F₀
  have hC := C_mul_C_q
  have hCadd := C_add_C_q
  have hCsub := C_sub_C_q
  have hD9 : (1 + PowerSeries.C b9 * PowerSeries.X) * D10 - PowerSeries.X ^ 2 * N10 = D9 := by
    have hq2 : -4 * p * (8 * p + 3) - c10 = 0 := by dsimp [c10]; ring
    have hq3 : 8 * p + b9 * (-4 * p * (8 * p + 3)) = 0 := by
      dsimp [b9]; field_simp [hp83]; ring
    have hq4 : b9 * (8 * p) = 16 * p / (8 * p + 3) := by
      dsimp [b9]; field_simp [hp83]; ring
    dsimp [D10, N10, D9]
    calc
      (1 + PowerSeries.C b9 * PowerSeries.X) *
          (1 + (PowerSeries.C (-4 * p * (8 * p + 3)) * PowerSeries.X ^ 2 +
            PowerSeries.C (8 * p) * PowerSeries.X ^ 3) * F₀) -
          PowerSeries.X ^ 2 * (PowerSeries.C c10 * F₀)
        = 1 + PowerSeries.C b9 * PowerSeries.X +
            ((PowerSeries.C (-4 * p * (8 * p + 3)) - PowerSeries.C c10) * PowerSeries.X ^ 2 +
              (PowerSeries.C (8 * p) + PowerSeries.C b9 *
                PowerSeries.C (-4 * p * (8 * p + 3))) * PowerSeries.X ^ 3 +
              (PowerSeries.C b9 * PowerSeries.C (8 * p)) * PowerSeries.X ^ 4) * F₀ := by ring
      _ = 1 + PowerSeries.C (2 / (8 * p + 3)) * PowerSeries.X +
            PowerSeries.C (16 * p / (8 * p + 3)) * PowerSeries.X ^ 4 * F₀ := by
          simp only [hC, hCadd, hCsub, hq2, hq3, hq4, map_zero, zero_mul, zero_add, b9]
  have h9 : F4_step9 p * D9 = PowerSeries.C c9 * D10 := by
    have hraw := tauPrev_mul_denom 0 c9 (uL := 1 + PowerSeries.C b9 * PowerSeries.X)
      (G := F4_step10 p) (D_next := D10) (N_next := N10) (by simp) h10
    change F4_step9 p * ((1 + PowerSeries.C b9 * PowerSeries.X) * D10 -
      PowerSeries.X ^ (0 + 2) * N10) = PowerSeries.C c9 * PowerSeries.X ^ 0 * D10 at hraw
    simpa [hD9] using hraw
  have hD8 :
      (1 + PowerSeries.C b8 * PowerSeries.X) * D9 -
        PowerSeries.X ^ 2 * (PowerSeries.C c9 * D10) = 1 := by
    have hu1 : 2 / (8 * p + 3) + b8 = 0 := by dsimp [b8]; ring
    have hu2 : b8 * (2 / (8 * p + 3)) - c9 = 0 := by dsimp [b8, c9]; field_simp [hp83]; ring
    have hv4 : 16 * p / (8 * p + 3) - c9 * (-4 * p * (8 * p + 3)) = 0 := by
      dsimp [c9]; field_simp [hp83]; ring
    have hv5 : b8 * (16 * p / (8 * p + 3)) - c9 * (8 * p) = 0 := by
      dsimp [b8, c9]; field_simp [hp83]; ring
    dsimp [D9, D10]
    calc
      (1 + PowerSeries.C b8 * PowerSeries.X) *
          (1 + PowerSeries.C (2 / (8 * p + 3)) * PowerSeries.X +
            PowerSeries.C (16 * p / (8 * p + 3)) * PowerSeries.X ^ 4 * F₀) -
        PowerSeries.X ^ 2 * (PowerSeries.C c9 *
          (1 + (PowerSeries.C (-4 * p * (8 * p + 3)) * PowerSeries.X ^ 2 +
            PowerSeries.C (8 * p) * PowerSeries.X ^ 3) * F₀))
        = 1 + (PowerSeries.C (2 / (8 * p + 3)) + PowerSeries.C b8) * PowerSeries.X +
            (PowerSeries.C b8 * PowerSeries.C (2 / (8 * p + 3)) -
              PowerSeries.C c9) * PowerSeries.X ^ 2 +
            ((PowerSeries.C (16 * p / (8 * p + 3)) -
                PowerSeries.C c9 * PowerSeries.C (-4 * p * (8 * p + 3))) * PowerSeries.X ^ 4 +
              (PowerSeries.C b8 * PowerSeries.C (16 * p / (8 * p + 3)) -
                PowerSeries.C c9 * PowerSeries.C (8 * p)) * PowerSeries.X ^ 5) * F₀ := by ring
      _ = 1 := by
          simp only [hC, hCadd, hCsub, hu1, hu2, hv4, hv5, map_zero, zero_mul, add_zero]
  have h8 : F4_step8 p * 1 = PowerSeries.C c8 * D9 := by
    have hraw := tauPrev_mul_denom 0 c8 (uL := 1 + PowerSeries.C b8 * PowerSeries.X)
      (G := F4_step9 p) (D_next := D9) (N_next := PowerSeries.C c9 * D10) (by simp) h9
    change F4_step8 p * ((1 + PowerSeries.C b8 * PowerSeries.X) * D9 -
      PowerSeries.X ^ (0 + 2) * (PowerSeries.C c9 * D10)) =
      PowerSeries.C c8 * PowerSeries.X ^ 0 * D9 at hraw
    simpa [hD8] using hraw
  rw [mul_one] at h8
  rw [h8]
  have hq1 : c8 * (2 / (8 * p + 3)) = 1 / (8 * p) := by
    dsimp [c8]; field_simp [hp0, hp83]; ring
  have hq4 : c8 * (16 * p / (8 * p + 3)) = 1 := by
    dsimp [c8]; field_simp [hp0, hp83]
  dsimp [D9, sec3_F4_F8, F₀]
  calc
    PowerSeries.C c8 *
        (1 + PowerSeries.C (2 / (8 * p + 3)) * PowerSeries.X +
          PowerSeries.C (16 * p / (8 * p + 3)) * PowerSeries.X ^ 4 * motzkinPowSeries ℚ 4)
      = PowerSeries.C c8 + (PowerSeries.C c8 * PowerSeries.C (2 / (8 * p + 3))) * PowerSeries.X +
          (PowerSeries.C c8 * PowerSeries.C (16 * p / (8 * p + 3))) *
            PowerSeries.X ^ 4 * motzkinPowSeries ℚ 4 := by ring
    _ = PowerSeries.C ((8 * p + 3) / (16 * p)) + PowerSeries.C (1 / (8 * p)) * PowerSeries.X +
          PowerSeries.X ^ 4 * motzkinPowSeries ℚ 4 := by
        simp only [hC, hq1, hq4, map_one, one_mul, c8]

/-! ### Segment B (steps 5–7): $F_5^{(p)} \to F_6^{(p)} \to F_7^{(p)} \to F_8^{(p)}$ -/

private noncomputable def F4_uL7 : ℚ⟦X⟧ :=
  1 + PowerSeries.C (-4 : ℚ) * PowerSeries.X + PowerSeries.C (2 : ℚ) * PowerSeries.X ^ 2 +
    PowerSeries.C (4 : ℚ) * PowerSeries.X ^ 3

private noncomputable def F4_step7 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 2 ((8 * p - 3) / (16 * p)) F4_uL7 (sec3_F4_F8 p)

private noncomputable def F4_step6 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (-4 / (8 * p - 3) ^ 2) (1 + PowerSeries.C (2 / (8 * p - 3)) * PowerSeries.X)
    (F4_step7 p)

private noncomputable def F4_step5 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (-4 * p * (8 * p - 3)) (1 + PowerSeries.C (-2 / (8 * p - 3)) * PowerSeries.X)
    (F4_step6 p)

private theorem F4_step5_eq {p : ℚ} (k : ℕ) (hp : p = (k : ℚ) + 1) :
    F4_step5 p = sec3_F4_F5 p := by
  obtain ⟨hp0, _, _, hp8m3, _, _⟩ := F4_denoms_ne_zero k hp
  let F₀ := motzkinPowSeries ℚ 4
  have hF4 := motzkinPowSeries_functional_eq_four ℚ
  let c7 : ℚ := (8 * p - 3) / (16 * p)
  let c6 : ℚ := -4 / (8 * p - 3) ^ 2
  let c5 : ℚ := -4 * p * (8 * p - 3)
  let b6 : ℚ := 2 / (8 * p - 3)
  let b5 : ℚ := -2 / (8 * p - 3)
  let D7 : ℚ⟦X⟧ :=
    1 + (PowerSeries.C ((8 * p - 3) / (16 * p)) * PowerSeries.X ^ 4 +
      PowerSeries.C (-1 / (8 * p)) * PowerSeries.X ^ 5) * F₀
  let N7 : ℚ⟦X⟧ := PowerSeries.C c7 * PowerSeries.X ^ 2 * F₀
  have h7 : F4_step7 p * D7 = N7 := by
    have hu7 : PowerSeries.constantCoeff F4_uL7 = 1 := by dsimp [F4_uL7]; simp
    have hraw := tauPrev_mul_denom 2 c7 (uL := F4_uL7) (G := sec3_F4_F8 p)
      (D_next := 1) (N_next := sec3_F4_F8 p) hu7 (mul_one _)
    change F4_step7 p * (F4_uL7 * 1 - PowerSeries.X ^ (2 + 2) * sec3_F4_F8 p) =
      PowerSeries.C c7 * PowerSeries.X ^ 2 * 1 at hraw
    have hmulF0 :
        F₀ * (F4_uL7 * 1 - PowerSeries.X ^ (2 + 2) * sec3_F4_F8 p) = D7 := by
      dsimp [D7, F4_uL7, sec3_F4_F8, F₀]
      have h4 : PowerSeries.C ((8 * p - 3) / (16 * p)) =
          1 - PowerSeries.C ((8 * p + 3) / (16 * p)) := by
        rw [← map_one (PowerSeries.C : ℚ →+* ℚ⟦X⟧), ← map_sub]
        congr 1; field_simp [hp0]; ring
      have h5 : PowerSeries.C (-1 / (8 * p)) = -PowerSeries.C (1 / (8 * p)) := by
        rw [← map_neg]; congr 1; ring
      have hc4 : PowerSeries.C (-4 : ℚ) = (-4 : ℚ⟦X⟧) := by rw [map_neg, map_ofNat]
      have hc2 : PowerSeries.C (2 : ℚ) = (2 : ℚ⟦X⟧) := map_ofNat _ 2
      have hc4p : PowerSeries.C (4 : ℚ) = (4 : ℚ⟦X⟧) := map_ofNat _ 4
      rw [h4, h5, hc4, hc2, hc4p]
      linear_combination hF4
    calc
      F4_step7 p * D7
        = F₀ * (F4_step7 p * (F4_uL7 * 1 - PowerSeries.X ^ (2 + 2) * sec3_F4_F8 p)) := by
            rw [← hmulF0]; ring
      _ = F₀ * (PowerSeries.C c7 * PowerSeries.X ^ 2 * 1) := by rw [hraw]
      _ = N7 := by dsimp [N7]; ring
  let D6 : ℚ⟦X⟧ :=
    1 + PowerSeries.C (2 / (8 * p - 3)) * PowerSeries.X +
      PowerSeries.C (-1 / (4 * p * (8 * p - 3))) * PowerSeries.X ^ 6 * F₀
  have hC := C_mul_C_q
  have hCadd := C_add_C_q
  have hCsub := C_sub_C_q
  have hD6 : (1 + PowerSeries.C b6 * PowerSeries.X) * D7 - PowerSeries.X ^ 2 * N7 = D6 := by
    have hq4 : (8 * p - 3) / (16 * p) - c7 = 0 := by dsimp [c7]; ring
    have hq5 : -1 / (8 * p) + b6 * ((8 * p - 3) / (16 * p)) = 0 := by
      dsimp [b6]; field_simp [hp0, hp8m3]; ring
    have hq6 : b6 * (-1 / (8 * p)) = -1 / (4 * p * (8 * p - 3)) := by
      dsimp [b6]; field_simp [hp0, hp8m3]; ring
    dsimp [D7, N7, D6]
    calc
      (1 + PowerSeries.C b6 * PowerSeries.X) *
          (1 + (PowerSeries.C ((8 * p - 3) / (16 * p)) * PowerSeries.X ^ 4 +
            PowerSeries.C (-1 / (8 * p)) * PowerSeries.X ^ 5) * F₀) -
          PowerSeries.X ^ 2 * (PowerSeries.C c7 * PowerSeries.X ^ 2 * F₀)
        = 1 + PowerSeries.C b6 * PowerSeries.X +
            ((PowerSeries.C ((8 * p - 3) / (16 * p)) - PowerSeries.C c7) * PowerSeries.X ^ 4 +
              (PowerSeries.C (-1 / (8 * p)) +
                PowerSeries.C b6 * PowerSeries.C ((8 * p - 3) / (16 * p))) * PowerSeries.X ^ 5 +
              (PowerSeries.C b6 * PowerSeries.C (-1 / (8 * p))) * PowerSeries.X ^ 6) * F₀ := by
            ring
      _ = 1 + PowerSeries.C (2 / (8 * p - 3)) * PowerSeries.X +
            PowerSeries.C (-1 / (4 * p * (8 * p - 3))) * PowerSeries.X ^ 6 * F₀ := by
          simp only [hC, hCadd, hCsub, hq4, hq5, hq6, map_zero, zero_mul, zero_add, b6]
  have h6 : F4_step6 p * D6 = PowerSeries.C c6 * D7 := by
    have hraw := tauPrev_mul_denom 0 c6 (uL := 1 + PowerSeries.C b6 * PowerSeries.X)
      (G := F4_step7 p) (D_next := D7) (N_next := N7) (by simp) h7
    change F4_step6 p * ((1 + PowerSeries.C b6 * PowerSeries.X) * D7 -
      PowerSeries.X ^ (0 + 2) * N7) = PowerSeries.C c6 * PowerSeries.X ^ 0 * D7 at hraw
    simpa [hD6] using hraw
  have hD5 :
      (1 + PowerSeries.C b5 * PowerSeries.X) * D6 -
        PowerSeries.X ^ 2 * (PowerSeries.C c6 * D7) = 1 := by
    have hu1 : 2 / (8 * p - 3) + b5 = 0 := by dsimp [b5]; ring
    have hu2 : b5 * (2 / (8 * p - 3)) - c6 = 0 := by dsimp [b5, c6]; field_simp [hp8m3]; ring
    have hv6 : -1 / (4 * p * (8 * p - 3)) - c6 * ((8 * p - 3) / (16 * p)) = 0 := by
      dsimp [c6]; field_simp [hp0, hp8m3]; ring
    have hv7 : b5 * (-1 / (4 * p * (8 * p - 3))) - c6 * (-1 / (8 * p)) = 0 := by
      dsimp [b5, c6]; field_simp [hp0, hp8m3]; ring
    dsimp [D6, D7]
    calc
      (1 + PowerSeries.C b5 * PowerSeries.X) *
          (1 + PowerSeries.C (2 / (8 * p - 3)) * PowerSeries.X +
            PowerSeries.C (-1 / (4 * p * (8 * p - 3))) * PowerSeries.X ^ 6 * F₀) -
        PowerSeries.X ^ 2 * (PowerSeries.C c6 *
          (1 + (PowerSeries.C ((8 * p - 3) / (16 * p)) * PowerSeries.X ^ 4 +
            PowerSeries.C (-1 / (8 * p)) * PowerSeries.X ^ 5) * F₀))
        = 1 + (PowerSeries.C (2 / (8 * p - 3)) + PowerSeries.C b5) * PowerSeries.X +
            (PowerSeries.C b5 * PowerSeries.C (2 / (8 * p - 3)) -
              PowerSeries.C c6) * PowerSeries.X ^ 2 +
            ((PowerSeries.C (-1 / (4 * p * (8 * p - 3))) -
                PowerSeries.C c6 * PowerSeries.C ((8 * p - 3) / (16 * p))) * PowerSeries.X ^ 6 +
              (PowerSeries.C b5 * PowerSeries.C (-1 / (4 * p * (8 * p - 3))) -
                PowerSeries.C c6 * PowerSeries.C (-1 / (8 * p))) * PowerSeries.X ^ 7) * F₀ := by
            ring
      _ = 1 := by
          simp only [hC, hCadd, hCsub, hu1, hu2, hv6, hv7, map_zero, zero_mul, add_zero]
  have h5 : F4_step5 p * 1 = PowerSeries.C c5 * D6 := by
    have hraw := tauPrev_mul_denom 0 c5 (uL := 1 + PowerSeries.C b5 * PowerSeries.X)
      (G := F4_step6 p) (D_next := D6) (N_next := PowerSeries.C c6 * D7) (by simp) h6
    change F4_step5 p * ((1 + PowerSeries.C b5 * PowerSeries.X) * D6 -
      PowerSeries.X ^ (0 + 2) * (PowerSeries.C c6 * D7)) =
      PowerSeries.C c5 * PowerSeries.X ^ 0 * D6 at hraw
    simpa [hD5] using hraw
  rw [mul_one] at h5
  rw [h5]
  have hq1 : c5 * (2 / (8 * p - 3)) = -8 * p := by
    dsimp [c5]; rw [mul_div_assoc', div_eq_iff hp8m3]; ring
  have hq6 : c5 * (-1 / (4 * p * (8 * p - 3))) = 1 := by
    dsimp [c5]
    rw [mul_div_assoc', div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) hp0) hp8m3)]; ring
  dsimp [D6, sec3_F4_F5, F₀]
  calc
    PowerSeries.C c5 *
        (1 + PowerSeries.C (2 / (8 * p - 3)) * PowerSeries.X +
          PowerSeries.C (-1 / (4 * p * (8 * p - 3))) * PowerSeries.X ^ 6 * motzkinPowSeries ℚ 4)
      = PowerSeries.C c5 + (PowerSeries.C c5 * PowerSeries.C (2 / (8 * p - 3))) * PowerSeries.X +
          (PowerSeries.C c5 * PowerSeries.C (-1 / (4 * p * (8 * p - 3)))) *
            PowerSeries.X ^ 6 * motzkinPowSeries ℚ 4 := by ring
    _ = PowerSeries.C (-4 * p * (8 * p - 3)) + PowerSeries.C (-8 * p) * PowerSeries.X +
          PowerSeries.X ^ 6 * motzkinPowSeries ℚ 4 := by
        simp only [hC, hq1, hq6, map_one, one_mul, c5]

/-! ### Segment A (steps 1–4): $F_1^{(p)} \to \cdots \to F_5^{(p)}$ -/

private noncomputable def F4_step4 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (2 * (2 * p - 1) * (8 * p + 1))
    (1 + PowerSeries.C (-4 : ℚ) * PowerSeries.X) (sec3_F4_F5 p)

private noncomputable def F4_step3 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (-(8 * p - 9) / (2 * (2 * p - 1) * (8 * p + 1) ^ 2))
    (1 + PowerSeries.C (-2 / (8 * p + 1)) * PowerSeries.X) (F4_step4 p)

private noncomputable def F4_step2 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (-(8 * p + 1) / (2 * (2 * p - 1) * (8 * p - 9) ^ 2))
    (1 + PowerSeries.C (-20 / ((8 * p - 9) * (8 * p + 1))) * PowerSeries.X) (F4_step3 p)

private noncomputable def F4_step1 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (2 * (2 * p - 1) * (8 * p - 9))
    (1 + PowerSeries.C (2 / (8 * p - 9)) * PowerSeries.X) (F4_step2 p)

private theorem F4_step1_eq {p : ℚ} (k : ℕ) (hp : p = (k : ℚ) + 1) :
    F4_step1 p = sec3_F4_F1 p := by
  obtain ⟨_, hp2m1, hp8m9, _, hp8p1, _⟩ := F4_denoms_ne_zero k hp
  let F₀ := motzkinPowSeries ℚ 4
  have hF4 := motzkinPowSeries_functional_eq_four ℚ
  let c4 : ℚ := 2 * (2 * p - 1) * (8 * p + 1)
  let c3 : ℚ := -(8 * p - 9) / (2 * (2 * p - 1) * (8 * p + 1) ^ 2)
  let c2 : ℚ := -(8 * p + 1) / (2 * (2 * p - 1) * (8 * p - 9) ^ 2)
  let c1 : ℚ := 2 * (2 * p - 1) * (8 * p - 9)
  let b3 : ℚ := -2 / (8 * p + 1)
  let b2 : ℚ := -20 / ((8 * p - 9) * (8 * p + 1))
  let b1 : ℚ := 2 / (8 * p - 9)
  have hC := C_mul_C_q
  have hCadd := C_add_C_q
  have hCsub := C_sub_C_q
  let D4 : ℚ⟦X⟧ :=
    1 + (PowerSeries.C c4 * PowerSeries.X ^ 2 +
      PowerSeries.C (4 * (2 * p - 1)) * PowerSeries.X ^ 3 + PowerSeries.X ^ 4) * F₀
  let N4 : ℚ⟦X⟧ := PowerSeries.C c4 * F₀
  have h4 : F4_step4 p * D4 = N4 := by
    have hraw := tauPrev_mul_denom 0 c4 (uL := 1 + PowerSeries.C (-4 : ℚ) * PowerSeries.X)
      (G := sec3_F4_F5 p) (D_next := 1) (N_next := sec3_F4_F5 p) (by simp) (mul_one _)
    change F4_step4 p * ((1 + PowerSeries.C (-4 : ℚ) * PowerSeries.X) * 1 -
      PowerSeries.X ^ (0 + 2) * sec3_F4_F5 p) =
      PowerSeries.C c4 * PowerSeries.X ^ 0 * 1 at hraw
    have hmulF0 :
        F₀ * ((1 + PowerSeries.C (-4 : ℚ) * PowerSeries.X) * 1 -
          PowerSeries.X ^ (0 + 2) * sec3_F4_F5 p) = D4 := by
      dsimp [D4, c4, sec3_F4_F5, F₀]
      have h2 : PowerSeries.C (2 * (2 * p - 1) * (8 * p + 1)) =
          -2 - PowerSeries.C (-4 * p * (8 * p - 3)) := by
        rw [← map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 2, ← map_neg, ← map_sub]
        congr 1; ring
      have h3 : PowerSeries.C (4 * (2 * p - 1)) = -4 - PowerSeries.C (-8 * p) := by
        rw [← map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 4, ← map_neg, ← map_sub]
        congr 1; ring
      have hc4 : PowerSeries.C (-4 : ℚ) = (-4 : ℚ⟦X⟧) := by rw [map_neg, map_ofNat]
      rw [h2, h3, hc4]
      linear_combination hF4
    calc
      F4_step4 p * D4
        = F₀ * (F4_step4 p * ((1 + PowerSeries.C (-4 : ℚ) * PowerSeries.X) * 1 -
            PowerSeries.X ^ (0 + 2) * sec3_F4_F5 p)) := by rw [← hmulF0]; ring
      _ = F₀ * (PowerSeries.C c4 * PowerSeries.X ^ 0 * 1) := by rw [hraw]
      _ = N4 := by dsimp [N4]; ring
  let D3 : ℚ⟦X⟧ :=
    1 + PowerSeries.C (-2 / (8 * p + 1)) * PowerSeries.X +
      (PowerSeries.C (-(8 * p - 9) / (8 * p + 1)) * PowerSeries.X ^ 4 +
        PowerSeries.C (-2 / (8 * p + 1)) * PowerSeries.X ^ 5) * F₀
  have hD3 : (1 + PowerSeries.C b3 * PowerSeries.X) * D4 - PowerSeries.X ^ 2 * N4 = D3 := by
    have hq3 : 4 * (2 * p - 1) + b3 * c4 = 0 := by
      apply mul_right_cancel₀ hp8p1
      dsimp [b3, c4]
      rw [zero_mul, add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_cancel_right₀ _ hp8p1]
      ring
    have hq4 : 1 + b3 * (4 * (2 * p - 1)) = -(8 * p - 9) / (8 * p + 1) := by
      dsimp [b3]; field_simp [hp8p1]; ring
    have h1 : (1 : ℚ⟦X⟧) = PowerSeries.C (1 : ℚ) := (map_one _).symm
    dsimp [D4, N4, D3]
    calc
      (1 + PowerSeries.C b3 * PowerSeries.X) *
          (1 + (PowerSeries.C c4 * PowerSeries.X ^ 2 +
            PowerSeries.C (4 * (2 * p - 1)) * PowerSeries.X ^ 3 + PowerSeries.X ^ 4) * F₀) -
          PowerSeries.X ^ 2 * (PowerSeries.C c4 * F₀)
        = 1 + PowerSeries.C b3 * PowerSeries.X +
            ((PowerSeries.C (4 * (2 * p - 1)) + PowerSeries.C b3 * PowerSeries.C c4) *
                PowerSeries.X ^ 3 +
              (PowerSeries.C (1 : ℚ) + PowerSeries.C b3 * PowerSeries.C (4 * (2 * p - 1))) *
                PowerSeries.X ^ 4 +
              PowerSeries.C b3 * PowerSeries.X ^ 5) * F₀ := by
            rw [← h1]; ring
      _ = 1 + PowerSeries.C (-2 / (8 * p + 1)) * PowerSeries.X +
            (PowerSeries.C (-(8 * p - 9) / (8 * p + 1)) * PowerSeries.X ^ 4 +
              PowerSeries.C (-2 / (8 * p + 1)) * PowerSeries.X ^ 5) * F₀ := by
          simp only [hC, hCadd, hq3, hq4, map_zero, zero_mul, zero_add, b3]
  have h3 : F4_step3 p * D3 = PowerSeries.C c3 * D4 := by
    have hraw := tauPrev_mul_denom 0 c3 (uL := 1 + PowerSeries.C b3 * PowerSeries.X)
      (G := F4_step4 p) (D_next := D4) (N_next := N4) (by simp) h4
    change F4_step3 p * ((1 + PowerSeries.C b3 * PowerSeries.X) * D4 -
      PowerSeries.X ^ (0 + 2) * N4) = PowerSeries.C c3 * PowerSeries.X ^ 0 * D4 at hraw
    simpa [hD3] using hraw
  let D2 : ℚ⟦X⟧ :=
    1 + PowerSeries.C (-2 / (8 * p - 9)) * PowerSeries.X +
      PowerSeries.C (1 / (2 * (2 * p - 1) * (8 * p - 9))) * PowerSeries.X ^ 2 +
      PowerSeries.C (1 / (2 * (2 * p - 1) * (8 * p - 9))) * PowerSeries.X ^ 6 * F₀
  have hD2 :
      (1 + PowerSeries.C b2 * PowerSeries.X) * D3 -
        PowerSeries.X ^ 2 * (PowerSeries.C c3 * D4) = D2 := by
    let u31 := -2 / (8 * p + 1)
    let v34 := -(8 * p - 9) / (8 * p + 1)
    let v35 := -2 / (8 * p + 1)
    have hu1 : u31 + b2 = -2 / (8 * p - 9) := by
      dsimp [u31, b2]; field_simp [hp8m9, hp8p1]; ring
    have hu2 : b2 * u31 - c3 = 1 / (2 * (2 * p - 1) * (8 * p - 9)) := by
      have hd1 : 2 * (2 * p - 1) * (8 * p + 1) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hp2m1) (pow_ne_zero 2 hp8p1)
      have hd2 : 2 * (2 * p - 1) * (8 * p - 9) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hp2m1) hp8m9
      have hd : 2 * (2 * p - 1) * (8 * p - 9) * (8 * p + 1) ^ 2 ≠ 0 :=
        mul_ne_zero hd2 (pow_ne_zero 2 hp8p1)
      apply mul_right_cancel₀ hd
      dsimp [u31, b2, c3]
      rw [sub_mul, div_mul_div_comm, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
      rw [show -20 * -2 * (2 * (2 * p - 1) * (8 * p - 9) * (8 * p + 1) ^ 2) /
          ((8 * p - 9) * (8 * p + 1) * (8 * p + 1)) = -20 * -2 * (2 * (2 * p - 1)) from by
        rw [show -20 * -2 * (2 * (2 * p - 1) * (8 * p - 9) * (8 * p + 1) ^ 2) =
            -20 * -2 * (2 * (2 * p - 1)) * ((8 * p - 9) * (8 * p + 1) * (8 * p + 1)) by ring,
          mul_div_cancel_right₀ _ (mul_ne_zero (mul_ne_zero hp8m9 hp8p1) hp8p1)]]
      rw [show -(8 * p - 9) * (2 * (2 * p - 1) * (8 * p - 9) * (8 * p + 1) ^ 2) /
          (2 * (2 * p - 1) * (8 * p + 1) ^ 2) = -(8 * p - 9) ^ 2 from by
        rw [show -(8 * p - 9) * (2 * (2 * p - 1) * (8 * p - 9) * (8 * p + 1) ^ 2) =
            (-(8 * p - 9) ^ 2) * (2 * (2 * p - 1) * (8 * p + 1) ^ 2) by ring,
          mul_div_cancel_right₀ _ hd1]]
      rw [show 1 * (2 * (2 * p - 1) * (8 * p - 9) * (8 * p + 1) ^ 2) /
          (2 * (2 * p - 1) * (8 * p - 9)) = (8 * p + 1) ^ 2 from by
        rw [show 1 * (2 * (2 * p - 1) * (8 * p - 9) * (8 * p + 1) ^ 2) =
            (8 * p + 1) ^ 2 * (2 * (2 * p - 1) * (8 * p - 9)) by ring,
          mul_div_cancel_right₀ _ hd2]]
      ring
    have hv4 : v34 - c3 * c4 = 0 := by
      have hd : 2 * (2 * p - 1) * (8 * p + 1) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hp2m1) (pow_ne_zero 2 hp8p1)
      apply mul_right_cancel₀ hd
      dsimp [v34, c3, c4]
      rw [zero_mul, sub_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
        mul_div_cancel_right₀ _ hd]
      rw [show -(8 * p - 9) * (2 * (2 * p - 1) * (8 * p + 1) ^ 2) / (8 * p + 1) =
          -(8 * p - 9) * (2 * (2 * p - 1) * (8 * p + 1)) from by
        rw [show -(8 * p - 9) * (2 * (2 * p - 1) * (8 * p + 1) ^ 2) =
            -(8 * p - 9) * (2 * (2 * p - 1) * (8 * p + 1)) * (8 * p + 1) by ring,
          mul_div_cancel_right₀ _ hp8p1]]
      ring
    have hv5 : v35 + b2 * v34 - c3 * (4 * (2 * p - 1)) = 0 := by
      dsimp [v35, v34, b2, c3]; field_simp [hp2m1, hp8m9, hp8p1]; ring
    have hv6 : b2 * v35 - c3 = 1 / (2 * (2 * p - 1) * (8 * p - 9)) := hu2
    change (1 + PowerSeries.C b2 * PowerSeries.X) *
        (1 + PowerSeries.C u31 * PowerSeries.X +
          (PowerSeries.C v34 * PowerSeries.X ^ 4 + PowerSeries.C v35 * PowerSeries.X ^ 5) * F₀) -
      PowerSeries.X ^ 2 * (PowerSeries.C c3 *
        (1 + (PowerSeries.C c4 * PowerSeries.X ^ 2 +
          PowerSeries.C (4 * (2 * p - 1)) * PowerSeries.X ^ 3 + PowerSeries.X ^ 4) * F₀)) = D2
    calc
      (1 + PowerSeries.C b2 * PowerSeries.X) *
          (1 + PowerSeries.C u31 * PowerSeries.X +
            (PowerSeries.C v34 * PowerSeries.X ^ 4 +
              PowerSeries.C v35 * PowerSeries.X ^ 5) * F₀) -
        PowerSeries.X ^ 2 * (PowerSeries.C c3 *
          (1 + (PowerSeries.C c4 * PowerSeries.X ^ 2 +
            PowerSeries.C (4 * (2 * p - 1)) * PowerSeries.X ^ 3 + PowerSeries.X ^ 4) * F₀))
        = 1 + (PowerSeries.C u31 + PowerSeries.C b2) * PowerSeries.X +
            (PowerSeries.C b2 * PowerSeries.C u31 - PowerSeries.C c3) * PowerSeries.X ^ 2 +
            ((PowerSeries.C v34 - PowerSeries.C c3 * PowerSeries.C c4) * PowerSeries.X ^ 4 +
              (PowerSeries.C v35 + PowerSeries.C b2 * PowerSeries.C v34 -
                PowerSeries.C c3 * PowerSeries.C (4 * (2 * p - 1))) * PowerSeries.X ^ 5 +
              (PowerSeries.C b2 * PowerSeries.C v35 - PowerSeries.C c3) *
                PowerSeries.X ^ 6) * F₀ := by ring
      _ = D2 := by
          simp only [hC, hCadd, hCsub, hu1, hu2, hv4, hv5, hv6, map_zero, zero_mul, zero_add, D2]
  have h2 : F4_step2 p * D2 = PowerSeries.C c2 * D3 := by
    have hraw := tauPrev_mul_denom 0 c2 (uL := 1 + PowerSeries.C b2 * PowerSeries.X)
      (G := F4_step3 p) (D_next := D3) (N_next := PowerSeries.C c3 * D4) (by simp) h3
    change F4_step2 p * ((1 + PowerSeries.C b2 * PowerSeries.X) * D3 -
      PowerSeries.X ^ (0 + 2) * (PowerSeries.C c3 * D4)) =
      PowerSeries.C c2 * PowerSeries.X ^ 0 * D3 at hraw
    simpa [hD2] using hraw
  have hD1 :
      (1 + PowerSeries.C b1 * PowerSeries.X) * D2 -
        PowerSeries.X ^ 2 * (PowerSeries.C c2 * D3) = 1 := by
    let u21 := -2 / (8 * p - 9)
    let u22 := 1 / (2 * (2 * p - 1) * (8 * p - 9))
    let u31 := -2 / (8 * p + 1)
    let v34 := -(8 * p - 9) / (8 * p + 1)
    let v35 := -2 / (8 * p + 1)
    have hu1 : u21 + b1 = 0 := by dsimp [u21, b1]; ring
    have hu2 : u22 + b1 * u21 - c2 = 0 := by
      dsimp [u22, u21, b1, c2]; field_simp [hp2m1, hp8m9]; ring
    have hu3 : b1 * u22 - c2 * u31 = 0 := by
      dsimp [u22, b1, c2, u31]; field_simp [hp2m1, hp8m9, hp8p1]; ring
    have hv6 : u22 - c2 * v34 = 0 := by
      have hd1 : 2 * (2 * p - 1) * (8 * p - 9) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hp2m1) hp8m9
      have hd2 : 2 * (2 * p - 1) * (8 * p - 9) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hp2m1) (pow_ne_zero 2 hp8m9)
      dsimp [u22, c2, v34]
      rw [div_mul_div_comm, sub_eq_zero, div_eq_div_iff hd1 (mul_ne_zero hd2 hp8p1)]; ring
    have hv7 : b1 * u22 - c2 * v35 = 0 := by
      dsimp [u22, b1, c2, v35]; field_simp [hp2m1, hp8m9, hp8p1]; ring
    change (1 + PowerSeries.C b1 * PowerSeries.X) *
        (1 + PowerSeries.C u21 * PowerSeries.X + PowerSeries.C u22 * PowerSeries.X ^ 2 +
          PowerSeries.C u22 * PowerSeries.X ^ 6 * F₀) -
      PowerSeries.X ^ 2 * (PowerSeries.C c2 *
        (1 + PowerSeries.C u31 * PowerSeries.X +
          (PowerSeries.C v34 * PowerSeries.X ^ 4 + PowerSeries.C v35 * PowerSeries.X ^ 5) * F₀)) =
      1
    calc
      (1 + PowerSeries.C b1 * PowerSeries.X) *
          (1 + PowerSeries.C u21 * PowerSeries.X + PowerSeries.C u22 * PowerSeries.X ^ 2 +
            PowerSeries.C u22 * PowerSeries.X ^ 6 * F₀) -
        PowerSeries.X ^ 2 * (PowerSeries.C c2 *
          (1 + PowerSeries.C u31 * PowerSeries.X +
            (PowerSeries.C v34 * PowerSeries.X ^ 4 +
              PowerSeries.C v35 * PowerSeries.X ^ 5) * F₀))
        = 1 + (PowerSeries.C u21 + PowerSeries.C b1) * PowerSeries.X +
            (PowerSeries.C u22 + PowerSeries.C b1 * PowerSeries.C u21 -
              PowerSeries.C c2) * PowerSeries.X ^ 2 +
            (PowerSeries.C b1 * PowerSeries.C u22 -
              PowerSeries.C c2 * PowerSeries.C u31) * PowerSeries.X ^ 3 +
            ((PowerSeries.C u22 - PowerSeries.C c2 * PowerSeries.C v34) * PowerSeries.X ^ 6 +
              (PowerSeries.C b1 * PowerSeries.C u22 -
                PowerSeries.C c2 * PowerSeries.C v35) * PowerSeries.X ^ 7) * F₀ := by ring
      _ = 1 := by
          simp only [hC, hCadd, hCsub, hu1, hu2, hu3, hv6, hv7, map_zero, zero_mul, add_zero]
  have h1 : F4_step1 p * 1 = PowerSeries.C c1 * D2 := by
    have hraw := tauPrev_mul_denom 0 c1 (uL := 1 + PowerSeries.C b1 * PowerSeries.X)
      (G := F4_step2 p) (D_next := D2) (N_next := PowerSeries.C c2 * D3) (by simp) h2
    change F4_step1 p * ((1 + PowerSeries.C b1 * PowerSeries.X) * D2 -
      PowerSeries.X ^ (0 + 2) * (PowerSeries.C c2 * D3)) =
      PowerSeries.C c1 * PowerSeries.X ^ 0 * D2 at hraw
    simpa [hD1] using hraw
  rw [mul_one] at h1
  rw [h1]
  have hq0 : c1 = 32 * p ^ 2 - 52 * p + 18 := by dsimp [c1]; ring
  have hq1 : c1 * (-2 / (8 * p - 9)) = 4 - 8 * p := by
    dsimp [c1]
    have h1 : (2 * (2 * p - 1) * (8 * p - 9)) * (-2 / (8 * p - 9)) =
        (2 * (2 * p - 1) * (-2)) * ((8 * p - 9) / (8 * p - 9)) := by ring
    rw [h1, div_self hp8m9]; ring
  have hq2 : c1 * (1 / (2 * (2 * p - 1) * (8 * p - 9))) = 1 := by
    dsimp [c1]
    have h2 : 2 * (2 * p - 1) * (8 * p - 9) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hp2m1) hp8m9
    exact mul_one_div_cancel h2
  dsimp [D2, sec3_F4_F1, F₀]
  calc
    PowerSeries.C c1 *
        (1 + PowerSeries.C (-2 / (8 * p - 9)) * PowerSeries.X +
          PowerSeries.C (1 / (2 * (2 * p - 1) * (8 * p - 9))) * PowerSeries.X ^ 2 +
          PowerSeries.C (1 / (2 * (2 * p - 1) * (8 * p - 9))) *
            PowerSeries.X ^ 6 * motzkinPowSeries ℚ 4)
      = PowerSeries.C c1 +
          (PowerSeries.C c1 * PowerSeries.C (-2 / (8 * p - 9))) * PowerSeries.X +
          (PowerSeries.C c1 * PowerSeries.C (1 / (2 * (2 * p - 1) * (8 * p - 9)))) *
            PowerSeries.X ^ 2 +
          (PowerSeries.C c1 * PowerSeries.C (1 / (2 * (2 * p - 1) * (8 * p - 9)))) *
            PowerSeries.X ^ 6 * motzkinPowSeries ℚ 4 := by ring
    _ = PowerSeries.C (32 * p ^ 2 - 52 * p + 18) + PowerSeries.C (4 - 8 * p) * PowerSeries.X +
          PowerSeries.X ^ 2 + PowerSeries.X ^ 6 * motzkinPowSeries ℚ 4 := by
        rw [hC, hC, hq1, hq2, hq0, map_one, one_mul, one_mul]

/-! ### The $12$-step shift recursion and initial values for $r = 4$ -/

private lemma sec3_F4_segA_hankel {p : ℚ} (k : ℕ) (hp : p = (k : ℚ) + 1) (m : ℕ) :
    hankelDet (m + 4) (sec3_F4_F1 p) = -hankelDet m (sec3_F4_F5 p) := by
  obtain ⟨_, hp2m1, hp8m9, _, hp8p1, _⟩ := F4_denoms_ne_zero k hp
  rw [← F4_step1_eq k hp, F4_step1, hankelDet_tauPrev_d0,
    F4_step2, hankelDet_tauPrev_d0, F4_step3, hankelDet_tauPrev_d0,
    F4_step4, hankelDet_tauPrev_d0]
  let c1 := 2 * (2 * p - 1) * (8 * p - 9)
  let c2 := -(8 * p + 1) / (2 * (2 * p - 1) * (8 * p - 9) ^ 2)
  let c3 := -(8 * p - 9) / (2 * (2 * p - 1) * (8 * p + 1) ^ 2)
  let c4 := 2 * (2 * p - 1) * (8 * p + 1)
  have hp1 : c1 * c2 * c3 * c4 = 1 := by
    dsimp [c1, c2, c3, c4]
    have hd1 : 2 * (2 * p - 1) * (8 * p - 9) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hp2m1) (pow_ne_zero 2 hp8m9)
    have hd2 : 2 * (2 * p - 1) * (8 * p + 1) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hp2m1) (pow_ne_zero 2 hp8p1)
    rw [mul_assoc (2 * (2 * p - 1) * (8 * p - 9)), div_mul_div_comm, mul_div_assoc',
      div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hd1 hd2)]
    ring
  have hp4 : c1 ^ 4 * c2 ^ 3 * c3 ^ 2 * c4 = -1 := by
    dsimp [c1, c2, c3, c4]
    have hd1 : (2 * (2 * p - 1) * (8 * p - 9) ^ 2) ^ 3 ≠ 0 :=
      pow_ne_zero 3 (mul_ne_zero (mul_ne_zero two_ne_zero hp2m1) (pow_ne_zero 2 hp8m9))
    have hd2 : (2 * (2 * p - 1) * (8 * p + 1) ^ 2) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (mul_ne_zero two_ne_zero hp2m1) (pow_ne_zero 2 hp8p1))
    rw [div_pow, div_pow, mul_assoc ((2 * (2 * p - 1) * (8 * p - 9)) ^ 4), div_mul_div_comm,
      mul_div_assoc', div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hd1 hd2)]
    ring
  have hpow : c1 ^ (m + 3 + 1) * (c2 ^ (m + 2 + 1) * (c3 ^ (m + 1 + 1) * c4 ^ (m + 1))) = -1 := by
    calc
      c1 ^ (m + 3 + 1) * (c2 ^ (m + 2 + 1) * (c3 ^ (m + 1 + 1) * c4 ^ (m + 1)))
        = (c1 * c2 * c3 * c4) ^ m * (c1 ^ 4 * c2 ^ 3 * c3 ^ 2 * c4) := by
            simp only [pow_add, pow_one, mul_pow]; ring
      _ = 1 ^ m * (-1) := by rw [hp1, hp4]
      _ = -1 := by rw [one_pow, one_mul]
  change c1 ^ (m + 3 + 1) *
    (c2 ^ (m + 2 + 1) * (c3 ^ (m + 1 + 1) * (c4 ^ (m + 1) * hankelDet m (sec3_F4_F5 p)))) =
    -hankelDet m (sec3_F4_F5 p)
  linear_combination hankelDet m (sec3_F4_F5 p) * hpow

private lemma sec3_F4_segB_hankel {p : ℚ} (k : ℕ) (hp : p = (k : ℚ) + 1) (m : ℕ) :
    hankelDet (m + 5) (sec3_F4_F5 p) = 64 * p ^ 2 * hankelDet m (sec3_F4_F8 p) := by
  obtain ⟨hp0, _, _, hp8m3, _, _⟩ := F4_denoms_ne_zero k hp
  rw [← F4_step5_eq k hp, F4_step5, hankelDet_tauPrev_d0,
    F4_step6, hankelDet_tauPrev_d0, F4_step7, F4_uL7, hankelDet_tauPrev_d2]
  let c5 := -4 * p * (8 * p - 3)
  let c6 := -4 / (8 * p - 3) ^ 2
  let c7 := (8 * p - 3) / (16 * p)
  have hprod : c5 * c6 * c7 = 1 := by
    dsimp [c5, c6, c7]
    have hd1 : (8 * p - 3) ^ 2 ≠ 0 := pow_ne_zero 2 hp8m3
    have hd2 : 16 * p ≠ 0 := mul_ne_zero (by norm_num) hp0
    rw [mul_assoc (-4 * p * (8 * p - 3)), div_mul_div_comm, mul_div_assoc',
      div_eq_iff (mul_ne_zero hd1 hd2)]; ring
  have hconst : c5 ^ 5 * c6 ^ 4 * (-c7 ^ 3) = 64 * p ^ 2 := by
    dsimp [c5, c6, c7]
    have hd1 : ((8 * p - 3) ^ 2) ^ 4 ≠ 0 := pow_ne_zero 4 (pow_ne_zero 2 hp8m3)
    have hd2 : (16 * p) ^ 3 ≠ 0 := pow_ne_zero 3 (mul_ne_zero (by norm_num) hp0)
    rw [div_pow, div_pow, ← neg_div, mul_assoc ((-4 * p * (8 * p - 3)) ^ 5), div_mul_div_comm,
      mul_div_assoc', div_eq_iff (mul_ne_zero hd1 hd2)]; ring
  have hpow : c5 ^ (m + 4 + 1) * (c6 ^ (m + 3 + 1) * (-c7 ^ (m + 3))) = 64 * p ^ 2 := by
    calc
      c5 ^ (m + 4 + 1) * (c6 ^ (m + 3 + 1) * (-c7 ^ (m + 3)))
        = (c5 * c6 * c7) ^ m * (c5 ^ 5 * c6 ^ 4 * (-c7 ^ 3)) := by
            simp only [pow_add, pow_one, mul_pow]; ring
      _ = 1 ^ m * (64 * p ^ 2) := by rw [hprod, hconst]
      _ = 64 * p ^ 2 := by rw [one_pow, one_mul]
  change c5 ^ (m + 4 + 1) *
    (c6 ^ (m + 3 + 1) * (-c7 ^ (m + 3) * hankelDet m (sec3_F4_F8 p))) =
    64 * p ^ 2 * hankelDet m (sec3_F4_F8 p)
  linear_combination hankelDet m (sec3_F4_F8 p) * hpow

private lemma sec3_F4_segC_hankel {p : ℚ} (k : ℕ) (hp : p = (k : ℚ) + 1) (m : ℕ) :
    hankelDet (m + 3) (sec3_F4_F8 p) = (-1 / (64 * p ^ 2)) * hankelDet m (sec3_F4_F1 (p + 1)) := by
  obtain ⟨hp0, _, _, _, _, hp83⟩ := F4_denoms_ne_zero k hp
  rw [← F4_step8_eq k hp, F4_step8, hankelDet_tauPrev_d0,
    F4_step9, hankelDet_tauPrev_d0, F4_step10, hankelDet_tauPrev_d0]
  let c8 := (8 * p + 3) / (16 * p)
  let c9 := -4 / (8 * p + 3) ^ 2
  let c10 := -4 * p * (8 * p + 3)
  have hprod : c8 * c9 * c10 = 1 := by
    dsimp [c8, c9, c10]
    have hd1 : 16 * p ≠ 0 := mul_ne_zero (by norm_num) hp0
    have hd2 : (8 * p + 3) ^ 2 ≠ 0 := pow_ne_zero 2 hp83
    rw [div_mul_div_comm, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hd1 hd2)]; ring
  have hconst : c8 ^ 3 * c9 ^ 2 * c10 = -1 / (64 * p ^ 2) := by
    dsimp [c8, c9, c10]
    have hd1 : (16 * p) ^ 3 ≠ 0 := pow_ne_zero 3 (mul_ne_zero (by norm_num) hp0)
    have hd2 : ((8 * p + 3) ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 2 hp83)
    have hd3 : 64 * p ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hp0)
    rw [div_pow, div_pow, div_mul_div_comm, div_mul_eq_mul_div,
      div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]; ring
  have hpow : c8 ^ (m + 2 + 1) * (c9 ^ (m + 1 + 1) * c10 ^ (m + 1)) = -1 / (64 * p ^ 2) := by
    calc
      c8 ^ (m + 2 + 1) * (c9 ^ (m + 1 + 1) * c10 ^ (m + 1))
        = (c8 * c9 * c10) ^ m * (c8 ^ 3 * c9 ^ 2 * c10) := by
            simp only [pow_add, pow_one, mul_pow]; ring
      _ = 1 ^ m * (-1 / (64 * p ^ 2)) := by rw [hprod, hconst]
      _ = -1 / (64 * p ^ 2) := by rw [one_pow, one_mul]
  change c8 ^ (m + 2 + 1) *
    (c9 ^ (m + 1 + 1) * (c10 ^ (m + 1) * hankelDet m (sec3_F4_F1 (p + 1)))) =
    (-1 / (64 * p ^ 2)) * hankelDet m (sec3_F4_F1 (p + 1))
  linear_combination hankelDet m (sec3_F4_F1 (p + 1)) * hpow

/-- The $12$-step shift recursion for $r = 4$ (`main.tex:469`):
$H_{m+12}(F_1^{(p)}) = H_m(F_1^{(p+1)})$ for every $p = k + 1$. -/
theorem sec3_F4_recursion (k m : ℕ) :
    hankelDet (m + 12) (sec3_F4_F1 ((k : ℚ) + 1)) =
      hankelDet m (sec3_F4_F1 ((k : ℚ) + 2)) := by
  have hp0 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hA := sec3_F4_segA_hankel k rfl (m + 8)
  have hB := sec3_F4_segB_hankel k rfl (m + 3)
  have hC := sec3_F4_segC_hankel k rfl m
  have h12 : m + 12 = m + 8 + 4 := by omega
  have h8 : m + 8 = m + 3 + 5 := by omega
  rw [h12, hA, h8, hB, hC]
  have hp2 : ((k : ℚ) + 1 + 1) = (k : ℚ) + 2 := by ring
  rw [hp2]
  field_simp [hp0]

/-- Iterated shift for $r = 4$ (`\eqref{e-4G4n}`, `main.tex:472`):
$H_{12n + j + 1}(F(x, 4)) = H_j(F_1^{(n+1)})$. -/
theorem sec3_eq_4G4n (n j : ℕ) :
    hankelDet (12 * n + j + 1) (motzkinPowSeries ℚ 4) =
      hankelDet j (sec3_F4_F1 ((n : ℚ) + 1)) := by
  rw [sec3_eq_4G0]
  suffices h : ∀ t k m : ℕ,
      hankelDet (12 * t + m) (sec3_F4_F1 ((k : ℚ) + 1)) =
        hankelDet m (sec3_F4_F1 (((k + t : ℕ) : ℚ) + 1)) by
    simpa [Nat.zero_add] using h n 0 j
  intro t
  induction t with
  | zero => intro k m; simp
  | succ t ih =>
    intro k m
    have hidx : 12 * (t + 1) + m = (12 * t + m) + 12 := by omega
    rw [hidx, sec3_F4_recursion]
    have hcast : ((k : ℚ) + 2) = (((k + 1 : ℕ) : ℚ) + 1) := by push_cast; ring
    rw [hcast, ih (k + 1) m]
    have hkt : k + 1 + t = k + (t + 1) := by omega
    rw [hkt]

/-- Initial values $H_0(F_1^{(n+1)}), \dots, H_{12}(F_1^{(n+1)})$ from Section 3.2
(`main.tex:476-482`). -/
theorem sec3_F4_initial_values (n : ℕ) :
    let q : ℚ := (n : ℚ)
    let F := sec3_F4_F1 (q + 1)
    hankelDet 0 F = 1 ∧
    hankelDet 1 F = 2 * (2 * q + 1) * (8 * q - 1) ∧
    hankelDet 2 F = -2 * (8 * q + 9) * (2 * q + 1) ∧
    hankelDet 3 F = -1 ∧
    hankelDet 4 F = -1 ∧
    hankelDet 5 F = 4 * (q + 1) * (8 * q + 5) ∧
    hankelDet 6 F = 64 * (q + 1) ^ 2 ∧
    hankelDet 7 F = 0 ∧
    hankelDet 8 F = 0 ∧
    hankelDet 9 F = -64 * (q + 1) ^ 2 ∧
    hankelDet 10 F = -4 * (q + 1) * (8 * q + 11) ∧
    hankelDet 11 F = 1 ∧
    hankelDet 12 F = 1 := by
  dsimp only
  set p : ℚ := (n : ℚ) + 1
  have hp : p = (n : ℚ) + 1 := rfl
  obtain ⟨hp0, hp2m1, hp8m9, hp8m3, hp8p1, hp8p3⟩ := F4_denoms_ne_zero n hp
  have hA1 : ∀ m, hankelDet (m + 1) (sec3_F4_F1 p) =
      (2 * (2 * p - 1) * (8 * p - 9)) ^ (m + 1) * hankelDet m (F4_step2 p) := by
    intro m; rw [← F4_step1_eq n hp, F4_step1, hankelDet_tauPrev_d0]
  have hA2 : ∀ m, hankelDet (m + 1) (F4_step2 p) =
      (-(8 * p + 1) / (2 * (2 * p - 1) * (8 * p - 9) ^ 2)) ^ (m + 1) *
        hankelDet m (F4_step3 p) := by
    intro m; rw [F4_step2, hankelDet_tauPrev_d0]
  have hA3 : ∀ m, hankelDet (m + 1) (F4_step3 p) =
      (-(8 * p - 9) / (2 * (2 * p - 1) * (8 * p + 1) ^ 2)) ^ (m + 1) *
        hankelDet m (F4_step4 p) := by
    intro m; rw [F4_step3, hankelDet_tauPrev_d0]
  have hB1 : ∀ m, hankelDet (m + 1) (sec3_F4_F5 p) =
      (-4 * p * (8 * p - 3)) ^ (m + 1) * hankelDet m (F4_step6 p) := by
    intro m; rw [← F4_step5_eq n hp, F4_step5, hankelDet_tauPrev_d0]
  have hB2 : ∀ m, hankelDet (m + 1) (F4_step6 p) =
      (-4 / (8 * p - 3) ^ 2) ^ (m + 1) * hankelDet m (F4_step7 p) := by
    intro m; rw [F4_step6, hankelDet_tauPrev_d0]
  have hC1 : ∀ m, hankelDet (m + 1) (sec3_F4_F8 p) =
      ((8 * p + 3) / (16 * p)) ^ (m + 1) * hankelDet m (F4_step9 p) := by
    intro m; rw [← F4_step8_eq n hp, F4_step8, hankelDet_tauPrev_d0]
  have hC2 : ∀ m, hankelDet (m + 1) (F4_step9 p) =
      (-4 / (8 * p + 3) ^ 2) ^ (m + 1) * hankelDet m (F4_step10 p) := by
    intro m; rw [F4_step9, hankelDet_tauPrev_d0]
  refine ⟨hankelDet_zero _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA1 0, hankelDet_zero, pow_one, mul_one, hp]; ring
  · rw [hA1 1, hA2 0, hankelDet_zero, mul_one]
    simp only [Nat.reduceAdd, pow_one]
    have hcalc : (2 * (2 * p - 1) * (8 * p - 9)) ^ 2 *
        (-(8 * p + 1) / (2 * (2 * p - 1) * (8 * p - 9) ^ 2)) =
        -2 * (2 * p - 1) * (8 * p + 1) := by
      rw [mul_div_assoc', div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero hp2m1)
        (pow_ne_zero 2 hp8m9))]; ring
    rw [hcalc, hp]; ring
  · rw [hA1 2, hA2 1, hA3 0, hankelDet_zero, mul_one]
    simp only [Nat.reduceAdd, pow_one]
    have hd1 : (2 * (2 * p - 1) * (8 * p - 9) ^ 2) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (mul_ne_zero two_ne_zero hp2m1) (pow_ne_zero 2 hp8m9))
    have hd2 : 2 * (2 * p - 1) * (8 * p + 1) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hp2m1) (pow_ne_zero 2 hp8p1)
    rw [div_pow, div_mul_div_comm, mul_div_assoc', div_eq_iff (mul_ne_zero hd1 hd2)]; ring
  · have h := sec3_F4_segA_hankel n hp 0
    rw [zero_add, hankelDet_zero] at h; exact h
  · have h := sec3_F4_segA_hankel n hp 1
    rw [show 1 + 4 = 5 from rfl] at h
    rw [h, hB1 0, hankelDet_zero, pow_one, mul_one, hp]; ring
  · have h := sec3_F4_segA_hankel n hp 2
    rw [show 2 + 4 = 6 from rfl] at h
    rw [h, hB1 1, hB2 0, hankelDet_zero, mul_one]
    simp only [Nat.reduceAdd, pow_one]
    have hcalc : -((-4 * p * (8 * p - 3)) ^ 2 * (-4 / (8 * p - 3) ^ 2)) = 64 * p ^ 2 := by
      rw [mul_div_assoc', ← neg_div, div_eq_iff (pow_ne_zero 2 hp8m3)]; ring
    rw [hcalc, hp]
  · have h := sec3_F4_segA_hankel n hp 3
    rw [show 3 + 4 = 7 from rfl] at h
    rw [h, hB1 2, hB2 1, F4_step7, hankelDet_tauPrev_d2_eq_zero (by omega) (by omega)]
    simp
  · have h := sec3_F4_segA_hankel n hp 4
    rw [show 4 + 4 = 8 from rfl] at h
    rw [h, hB1 3, hB2 2, F4_step7, hankelDet_tauPrev_d2_eq_zero (by omega) (by omega)]
    simp
  · have hA := sec3_F4_segA_hankel n hp 5
    have hB := sec3_F4_segB_hankel n hp 0
    rw [show 5 + 4 = 9 from rfl] at hA
    rw [zero_add, hankelDet_zero, mul_one] at hB
    rw [hA, hB, hp]; ring
  · have hA := sec3_F4_segA_hankel n hp 6
    have hB := sec3_F4_segB_hankel n hp 1
    rw [show 6 + 4 = 10 from rfl] at hA
    rw [show 1 + 5 = 6 from rfl] at hB
    rw [hA, hB, hC1 0, hankelDet_zero, pow_one, mul_one]
    have hcalc : -(64 * p ^ 2 * ((8 * p + 3) / (16 * p))) = -4 * p * (8 * p + 3) := by
      rw [mul_div_assoc', ← neg_div, div_eq_iff (mul_ne_zero (by norm_num) hp0)]; ring
    rw [hcalc, hp]; ring
  · have hA := sec3_F4_segA_hankel n hp 7
    have hB := sec3_F4_segB_hankel n hp 2
    rw [show 7 + 4 = 11 from rfl] at hA
    rw [show 2 + 5 = 7 from rfl] at hB
    rw [hA, hB, hC1 1, hC2 0, hankelDet_zero, mul_one]
    simp only [Nat.reduceAdd, pow_one]
    have hd1 : (16 * p) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (by norm_num) hp0)
    have hd2 : (8 * p + 3) ^ 2 ≠ 0 := pow_ne_zero 2 hp8p3
    rw [div_pow, div_mul_div_comm, mul_div_assoc', ← neg_div, div_eq_iff (mul_ne_zero hd1 hd2)]
    ring
  · have h := sec3_F4_recursion n 0
    rw [zero_add, hankelDet_zero] at h; exact h

/-! ### Theorem 4 (`\label{example-F4}`, repaired line 235 sign) -/

/-- Theorem 4 (`\label{example-F4}`, `main.tex:227-240`) over $\mathbb{Q}$, with the sharp
repaired sign $H_{12n+7}(F(x, 4)) = +64(n+1)^2$ matching Section 3.2 (`main.tex:478-480`). -/
theorem theorem4_rat (n : ℕ) :
    let q : ℚ := (n : ℚ)
    let F := motzkinPowSeries ℚ 4
    hankelDet (12 * n) F = 1 ∧
    hankelDet (12 * n + 1) F = 1 ∧
    hankelDet (12 * n + 2) F = 2 * (2 * q + 1) * (8 * q - 1) ∧
    hankelDet (12 * n + 3) F = -2 * (8 * q + 9) * (2 * q + 1) ∧
    hankelDet (12 * n + 4) F = -1 ∧
    hankelDet (12 * n + 5) F = -1 ∧
    hankelDet (12 * n + 6) F = 4 * (q + 1) * (8 * q + 5) ∧
    hankelDet (12 * n + 7) F = 64 * (q + 1) ^ 2 ∧
    hankelDet (12 * n + 8) F = 0 ∧
    hankelDet (12 * n + 9) F = 0 ∧
    hankelDet (12 * n + 10) F = -64 * (q + 1) ^ 2 ∧
    hankelDet (12 * n + 11) F = -4 * (q + 1) * (8 * q + 11) := by
  dsimp only
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _⟩ := sec3_F4_initial_values n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases n with
    | zero => simp [hankelDet_zero]
    | succ m =>
      have hidx : 12 * (m + 1) = 12 * m + 11 + 1 := by omega
      rw [hidx, sec3_eq_4G4n m 11]
      exact (sec3_F4_initial_values m).2.2.2.2.2.2.2.2.2.2.2.1
  · rw [show 12 * n + 1 = 12 * n + 0 + 1 by omega, sec3_eq_4G4n n 0]; exact h0
  · rw [show 12 * n + 2 = 12 * n + 1 + 1 by omega, sec3_eq_4G4n n 1]; exact h1
  · rw [show 12 * n + 3 = 12 * n + 2 + 1 by omega, sec3_eq_4G4n n 2]; exact h2
  · rw [show 12 * n + 4 = 12 * n + 3 + 1 by omega, sec3_eq_4G4n n 3]; exact h3
  · rw [show 12 * n + 5 = 12 * n + 4 + 1 by omega, sec3_eq_4G4n n 4]; exact h4
  · rw [show 12 * n + 6 = 12 * n + 5 + 1 by omega, sec3_eq_4G4n n 5]; exact h5
  · rw [show 12 * n + 7 = 12 * n + 6 + 1 by omega, sec3_eq_4G4n n 6]; exact h6
  · rw [show 12 * n + 8 = 12 * n + 7 + 1 by omega, sec3_eq_4G4n n 7]; exact h7
  · rw [show 12 * n + 9 = 12 * n + 8 + 1 by omega, sec3_eq_4G4n n 8]; exact h8
  · rw [show 12 * n + 10 = 12 * n + 9 + 1 by omega, sec3_eq_4G4n n 9]; exact h9
  · rw [show 12 * n + 11 = 12 * n + 10 + 1 by omega, sec3_eq_4G4n n 10]; exact h10

private lemma cast_int_eq_of_rat {a b : ℤ} (h : (a : ℚ) = (b : ℚ)) : a = b := by
  exact_mod_cast h

/-- **Theorem 4** (`\label{example-F4}`, `main.tex:227-240`, repaired sign at line 235) over any
commutative ring $R$: for every $n \in \mathbb{N}$, all twelve residue classes of
$H_{12n+j}(F(x, 4))$ are given by closed-form polynomials in $n$, with
$H_{12n+7}(F(x, 4)) = +64(n+1)^2$ and $H_{12n+10}(F(x, 4)) = -64(n+1)^2$. -/
theorem theorem4 (R : Type*) [CommRing R] (n : ℕ) :
    let F := motzkinPowSeries R 4
    hankelDet (12 * n) F = 1 ∧
    hankelDet (12 * n + 1) F = 1 ∧
    hankelDet (12 * n + 2) F = (2 * (2 * (n : ℤ) + 1) * (8 * (n : ℤ) - 1) : ℤ) ∧
    hankelDet (12 * n + 3) F = (-2 * (8 * (n : ℤ) + 9) * (2 * (n : ℤ) + 1) : ℤ) ∧
    hankelDet (12 * n + 4) F = -1 ∧
    hankelDet (12 * n + 5) F = -1 ∧
    hankelDet (12 * n + 6) F = (4 * ((n : ℤ) + 1) * (8 * (n : ℤ) + 5) : ℤ) ∧
    hankelDet (12 * n + 7) F = (64 * ((n : ℤ) + 1) ^ 2 : ℤ) ∧
    hankelDet (12 * n + 8) F = 0 ∧
    hankelDet (12 * n + 9) F = 0 ∧
    hankelDet (12 * n + 10) F = (-64 * ((n : ℤ) + 1) ^ 2 : ℤ) ∧
    hankelDet (12 * n + 11) F = (-4 * ((n : ℤ) + 1) * (8 * (n : ℤ) + 11) : ℤ) := by
  dsimp only
  have hmap : ∀ m : ℕ, hankelDet m (motzkinPowSeries R 4) =
      ((hankelDet m (motzkinPowSeries ℤ 4) : ℤ) : R) := by
    intro m
    simpa [Int.castRingHom] using (map_hankelDet_motzkinPowSeries (Int.castRingHom R) 4 m).symm
  have hQ : ∀ m : ℕ, ((hankelDet m (motzkinPowSeries ℤ 4) : ℤ) : ℚ) =
      hankelDet m (motzkinPowSeries ℚ 4) := by
    intro m
    simpa [Int.castRingHom] using map_hankelDet_motzkinPowSeries (Int.castRingHom ℚ) 4 m
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := theorem4_rat n
  have hz : ∀ (m : ℕ) (v : ℤ), hankelDet m (motzkinPowSeries ℚ 4) = (v : ℚ) →
      hankelDet m (motzkinPowSeries R 4) = (v : R) := by
    intro m v hv
    rw [hmap m]
    have hEq : hankelDet m (motzkinPowSeries ℤ 4) = v := cast_int_eq_of_rat (by rw [hQ m, hv])
    rw [hEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hz (12 * n) 1 (by simpa using h0)
  · simpa using hz (12 * n + 1) 1 (by simpa using h1)
  · exact hz (12 * n + 2) _ (by push_cast; exact h2)
  · exact hz (12 * n + 3) _ (by push_cast; exact h3)
  · simpa using hz (12 * n + 4) (-1) (by simpa using h4)
  · simpa using hz (12 * n + 5) (-1) (by simpa using h5)
  · exact hz (12 * n + 6) _ (by push_cast; exact h6)
  · exact hz (12 * n + 7) _ (by push_cast; exact h7)
  · simpa using hz (12 * n + 8) 0 (by simpa using h8)
  · simpa using hz (12 * n + 9) 0 (by simpa using h9)
  · exact hz (12 * n + 10) _ (by push_cast; exact h10)
  · exact hz (12 * n + 11) _ (by push_cast; exact h11)

/-- Disproof of the literal compiled line-235 statement of Theorem 4 (`main.tex:235`,
`arXiv:2502.21050v1`), which claims $H_{12n+7}(F(x, 4)) = -64(n+1)^2$: at $n = 0$,
$H_7(F(x, 4)) = +64 \neq -64$. -/
theorem not_theorem4_literal_compiled :
    ¬ (∀ n : ℕ,
      hankelDet (12 * n + 7) (motzkinPowSeries ℤ 4) = -64 * ((n : ℤ) + 1) ^ 2) := by
  intro h
  have h0 := h 0
  have htrue : hankelDet 7 (motzkinPowSeries ℤ 4) = 64 := by
    have ht := (theorem4 ℤ 0).2.2.2.2.2.2.2.1
    simpa using ht
  norm_num at h0
  omega

end

end Papers.arxiv_2502_21050
