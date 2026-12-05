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
# Theorem 5 ($r = 5$)

This module formalizes Theorem 5 (`\label{example-F5}`, `main.tex:242-256`) of Wang and Zhang,
*Hankel determinants for convolution powers of Motzkin numbers* (`arXiv:2502.21050v1`).

For $F(x, 5) = M(x)^5$, the Sulanke–Xin quadratic transformation produces a shifted-periodic
chain of order $13$ with Hankel shift $15$ and three checkpoints $F_1^{(p)}, F_6^{(p)},
F_{10}^{(p)}$.

## Errata note (Theorem 5, `main.tex:251`)

In the compiled theorem statement (`main.tex:251`), the authors wrote
`H_{15n+9}(F(x,5)) = H_{15n+12}(F(x,5)) = 1000(n+1)^3`, whereas the true signs are opposite:
$H_{15n+9}(F(x, 5)) = -1000(n+1)^3$ and $H_{15n+12}(F(x, 5)) = +1000(n+1)^3$. We prove the
sharp repaired Theorem 5 (`theorem5`) for every commutative ring $R$ and all $n \in \mathbb{N}$,
together with a disproof (`not_theorem5_literal_compiled`) of the literal line-251 sign typo.
-/

namespace Papers.arxiv_2502_21050

open PowerSeries

private lemma C_mul_C_q5 (a b : ℚ) :
    PowerSeries.C a * PowerSeries.C b = PowerSeries.C (a * b) :=
  (map_mul _ a b).symm

private lemma C_add_C_q5 (a b : ℚ) :
    PowerSeries.C a + PowerSeries.C b = PowerSeries.C (a + b) :=
  (map_add _ a b).symm

private lemma C_sub_C_q5 (a b : ℚ) :
    PowerSeries.C a - PowerSeries.C b = PowerSeries.C (a - b) :=
  (map_sub _ a b).symm

public section

/-! ### Polynomial factors and checkpoint series for $r = 5$ -/

/-- Auxiliary quadratic $B_1(p) = 50p^2 - 85p + 34$ for $r = 5$ ($p = n + 1$). -/
def F5_B1 (p : ℚ) : ℚ := 50 * p ^ 2 - 85 * p + 34

/-- Auxiliary quadratic $B_2(p) = 25p^2 - 25p - 2$ for $r = 5$. -/
def F5_B2 (p : ℚ) : ℚ := 25 * p ^ 2 - 25 * p - 2

/-- Auxiliary quadratic $B_3(p) = 50p^2 - 15p - 1$ for $r = 5$. -/
def F5_B3 (p : ℚ) : ℚ := 50 * p ^ 2 - 15 * p - 1

/-- Auxiliary quadratic $B_4(p) = 100p^2 - 80p + 13$ for $r = 5$. -/
def F5_B4 (p : ℚ) : ℚ := 100 * p ^ 2 - 80 * p + 13

/-- Auxiliary quadratic $B_5(p) = 100p^2 - 100p + 17$ for $r = 5$. -/
def F5_B5 (p : ℚ) : ℚ := 100 * p ^ 2 - 100 * p + 17

/-- Auxiliary quadratic $B_6(p) = 100p^2 + 100p + 17$ for $r = 5$. -/
def F5_B6 (p : ℚ) : ℚ := 100 * p ^ 2 + 100 * p + 17

/-- Auxiliary quadratic $B_7(p) = 100p^2 + 80p + 13$ for $r = 5$. -/
def F5_B7 (p : ℚ) : ℚ := 100 * p ^ 2 + 80 * p + 13

/-- Checkpoint $F_1^{(p)}(x) = 5(2p-1)B_1(p) + 5(2p-1)(5p-6)x + 5(2p-1)x^2 + x^3 + x^8 F(x, 5)$. -/
noncomputable def sec2_F5_F1 (p : ℚ) : ℚ⟦X⟧ :=
  PowerSeries.C (5 * (2 * p - 1) * F5_B1 p) +
    PowerSeries.C (5 * (2 * p - 1) * (5 * p - 6)) * PowerSeries.X +
    PowerSeries.C (5 * (2 * p - 1)) * PowerSeries.X ^ 2 +
    PowerSeries.X ^ 3 + PowerSeries.X ^ 8 * motzkinPowSeries ℚ 5

/-- Checkpoint $F_6^{(p)}(x) = 5p B_4(p) - 5p(10p-3)x + 10p x^2 + x^8 F(x, 5)$. -/
noncomputable def sec2_F5_F6 (p : ℚ) : ℚ⟦X⟧ :=
  PowerSeries.C (5 * p * F5_B4 p) +
    PowerSeries.C (-5 * p * (10 * p - 3)) * PowerSeries.X +
    PowerSeries.C (10 * p) * PowerSeries.X ^ 2 +
    PowerSeries.X ^ 8 * motzkinPowSeries ℚ 5

/-- Checkpoint $F_{10}^{(p)}(x) = \frac{B_6(p)}{40p} + \frac{10p+3}{20p}x - \frac{1}{10p}x^2
+ x^6 F(x, 5)$. -/
noncomputable def sec2_F5_F10 (p : ℚ) : ℚ⟦X⟧ :=
  PowerSeries.C (F5_B6 p / (40 * p)) +
    PowerSeries.C ((10 * p + 3) / (20 * p)) * PowerSeries.X +
    PowerSeries.C (-1 / (10 * p)) * PowerSeries.X ^ 2 +
    PowerSeries.X ^ 6 * motzkinPowSeries ℚ 5

/-- Initial $\tau$-step for $r = 5$: $H_{m+1}(F(x, 5)) = H_m(F_1^{(1)})$. -/
theorem sec2_F5_eq_G0 (m : ℕ) :
    hankelDet (m + 1) (motzkinPowSeries ℚ 5) = hankelDet m (sec2_F5_F1 1) := by
  have hstep : motzkinPowSeries ℚ 5 =
      tauPrev 0 1 (1 + PowerSeries.C (-5 : ℚ) * PowerSeries.X) (sec2_F5_F1 1) := by
    have hF5 := motzkinPowSeries_functional_eq_five ℚ
    have hmul : motzkinPowSeries ℚ 5 *
        (1 + PowerSeries.C (-5 : ℚ) * PowerSeries.X -
          PowerSeries.X ^ (0 + 2) * sec2_F5_F1 1) =
        PowerSeries.C (1 : ℚ) * PowerSeries.X ^ 0 := by
      dsimp [sec2_F5_F1, F5_B1]
      have hc5p : PowerSeries.C (5 : ℚ) = (5 : ℚ⟦X⟧) := map_ofNat _ 5
      have hc5m : PowerSeries.C (-5 : ℚ) = (-5 : ℚ⟦X⟧) := by rw [← hc5p, ← map_neg]
      have hc0 : PowerSeries.C (5 * (2 * (1 : ℚ) - 1) * (50 * 1 ^ 2 - 85 * 1 + 34)) =
          (-5 : ℚ⟦X⟧) := by rw [← hc5m]; congr 1; norm_num
      have hc1 : PowerSeries.C (5 * (2 * (1 : ℚ) - 1) * (5 * 1 - 6)) = (-5 : ℚ⟦X⟧) := by
        rw [← hc5m]; congr 1; norm_num
      have hc2 : PowerSeries.C (5 * (2 * (1 : ℚ) - 1)) = (5 : ℚ⟦X⟧) := by
        rw [← hc5p]; congr 1; norm_num
      rw [hc0, hc1, hc2, hc5m, map_one, pow_zero, mul_one]
      linear_combination hF5
    have hraw := tauPrev_mul_denom 0 (1 : ℚ)
      (uL := 1 + PowerSeries.C (-5 : ℚ) * PowerSeries.X)
      (G := sec2_F5_F1 1) (D_next := 1) (N_next := sec2_F5_F1 1) (by simp) (mul_one _)
    rw [mul_one, mul_one] at hraw
    exact eq_of_mul_eq_of_constantCoeff_eq_one (by simp) hmul hraw
  rw [hstep, hankelDet_tauPrev_d0, one_pow, one_mul]

/-! ### Non-vanishing of the $r = 5$ polynomial denominators -/

private lemma F5_B_ne_zero {p : ℚ} (k : ℕ) (hp : p = (k : ℚ) + 1) :
    p ≠ 0 ∧ 2 * p - 1 ≠ 0 ∧ F5_B1 p ≠ 0 ∧ F5_B2 p ≠ 0 ∧ F5_B3 p ≠ 0 ∧
      F5_B4 p ≠ 0 ∧ F5_B5 p ≠ 0 ∧ F5_B6 p ≠ 0 ∧ F5_B7 p ≠ 0 := by
  have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [F5_B1]; rw [hp]
    cases k with
    | zero => norm_num
    | succ m =>
      have hm : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
      have hpos : 50 * ((m : ℚ) + 1 + 1) ^ 2 - 85 * ((m : ℚ) + 1 + 1) + 34 =
          50 * (m : ℚ) ^ 2 + 115 * (m : ℚ) + 64 := by ring
      push_cast; linarith [sq_nonneg (m : ℚ)]
  · dsimp [F5_B2]; rw [hp]
    cases k with
    | zero => norm_num
    | succ m =>
      have hm : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
      have hpos : 25 * ((m : ℚ) + 1 + 1) ^ 2 - 25 * ((m : ℚ) + 1 + 1) - 2 =
          25 * (m : ℚ) ^ 2 + 75 * (m : ℚ) + 48 := by ring
      push_cast; linarith [sq_nonneg (m : ℚ)]
  · dsimp [F5_B3]; rw [hp]
    have hpos : 50 * ((k : ℚ) + 1) ^ 2 - 15 * ((k : ℚ) + 1) - 1 =
        50 * (k : ℚ) ^ 2 + 85 * (k : ℚ) + 34 := by ring
    linarith [sq_nonneg (k : ℚ)]
  · dsimp [F5_B4]; rw [hp]
    have hpos : 100 * ((k : ℚ) + 1) ^ 2 - 80 * ((k : ℚ) + 1) + 13 =
        100 * (k : ℚ) ^ 2 + 120 * (k : ℚ) + 33 := by ring
    linarith [sq_nonneg (k : ℚ)]
  · dsimp [F5_B5]; rw [hp]
    have hpos : 100 * ((k : ℚ) + 1) ^ 2 - 100 * ((k : ℚ) + 1) + 17 =
        100 * (k : ℚ) ^ 2 + 100 * (k : ℚ) + 17 := by ring
    linarith [sq_nonneg (k : ℚ)]
  · dsimp [F5_B6]; rw [hp]
    nlinarith
  · dsimp [F5_B7]; rw [hp]
    nlinarith

/-! ### Segment C (steps 10–13): $F_{10}^{(p)} \to \dots \to F_1^{(p+1)}$ -/

private noncomputable def F5_step13 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (-5 * p * F5_B7 p) (1 + PowerSeries.C (-5 : ℚ) * PowerSeries.X)
    (sec2_F5_F1 (p + 1))

private noncomputable def F5_step12 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (F5_B6 p / F5_B7 p ^ 2)
    (1 + PowerSeries.C (-(10 * p + 3) / F5_B7 p) * PowerSeries.X) (F5_step13 p)

private noncomputable def F5_step11 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (-8 * F5_B7 p / F5_B6 p ^ 2)
    (1 + PowerSeries.C ((10 * p + 3) * (F5_B6 p + 2 * F5_B7 p) / (F5_B6 p * F5_B7 p)) *
      PowerSeries.X)
    (F5_step12 p)

private noncomputable def F5_step10 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (F5_B6 p / (40 * p))
    (1 + PowerSeries.C (-2 * (10 * p + 3) / F5_B6 p) * PowerSeries.X) (F5_step11 p)

private theorem F5_step10_eq {p : ℚ} (k : ℕ) (hp : p = (k : ℚ) + 1) :
    F5_step10 p = sec2_F5_F10 p := by
  obtain ⟨hp0, _, _, _, _, _, _, hB6, hB7⟩ := F5_B_ne_zero k hp
  let F₀ := motzkinPowSeries ℚ 5
  have hF5 := motzkinPowSeries_functional_eq_five ℚ
  let B6 := F5_B6 p
  let B7 := F5_B7 p
  have hB6' : B6 ≠ 0 := hB6
  have hB7' : B7 ≠ 0 := hB7
  let c13 : ℚ := -5 * p * B7
  let c12 : ℚ := B6 / B7 ^ 2
  let c11 : ℚ := -8 * B7 / B6 ^ 2
  let c10 : ℚ := B6 / (40 * p)
  let b12 : ℚ := -(10 * p + 3) / B7
  let b11 : ℚ := (10 * p + 3) * (B6 + 2 * B7) / (B6 * B7)
  let b10 : ℚ := -2 * (10 * p + 3) / B6
  have hC := C_mul_C_q5
  have hCadd := C_add_C_q5
  have hCsub := C_sub_C_q5
  let D13 : ℚ⟦X⟧ :=
    1 + (PowerSeries.C (-5 * p * B7) * PowerSeries.X ^ 2 +
      PowerSeries.C (-5 * p * (10 * p + 3)) * PowerSeries.X ^ 3 +
      PowerSeries.C (-10 * p) * PowerSeries.X ^ 4) * F₀
  let N13 : ℚ⟦X⟧ := PowerSeries.C c13 * F₀
  have h13 : F5_step13 p * D13 = N13 := by
    have hraw := tauPrev_mul_denom 0 c13 (uL := 1 + PowerSeries.C (-5 : ℚ) * PowerSeries.X)
      (G := sec2_F5_F1 (p + 1)) (D_next := 1) (N_next := sec2_F5_F1 (p + 1))
      (by simp) (mul_one _)
    change F5_step13 p * ((1 + PowerSeries.C (-5 : ℚ) * PowerSeries.X) * 1 -
      PowerSeries.X ^ (0 + 2) * sec2_F5_F1 (p + 1)) =
      PowerSeries.C c13 * PowerSeries.X ^ 0 * 1 at hraw
    have hmulF0 :
        F₀ * ((1 + PowerSeries.C (-5 : ℚ) * PowerSeries.X) * 1 -
          PowerSeries.X ^ (0 + 2) * sec2_F5_F1 (p + 1)) = D13 := by
      dsimp [D13, sec2_F5_F1, F₀]
      have h2 : PowerSeries.C (-5 * p * B7) =
          -5 - PowerSeries.C (5 * (2 * (p + 1) - 1) * F5_B1 (p + 1)) := by
        rw [← map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 5, ← map_neg, ← map_sub]
        congr 1; dsimp [B7, F5_B7, F5_B1]; ring
      have h3 : PowerSeries.C (-5 * p * (10 * p + 3)) =
          -5 - PowerSeries.C (5 * (2 * (p + 1) - 1) * (5 * (p + 1) - 6)) := by
        rw [← map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 5, ← map_neg, ← map_sub]
        congr 1; ring
      have h4 : PowerSeries.C (-10 * p) = 5 - PowerSeries.C (5 * (2 * (p + 1) - 1)) := by
        rw [← map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 5, ← map_sub]
        congr 1; ring
      have hc5 : PowerSeries.C (-5 : ℚ) = (-5 : ℚ⟦X⟧) := by
        rw [← map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 5, ← map_neg]
      rw [h2, h3, h4, hc5]
      linear_combination hF5
    calc
      F5_step13 p * D13
        = F₀ * (F5_step13 p * ((1 + PowerSeries.C (-5 : ℚ) * PowerSeries.X) * 1 -
            PowerSeries.X ^ (0 + 2) * sec2_F5_F1 (p + 1))) := by rw [← hmulF0]; ring
      _ = F₀ * (PowerSeries.C c13 * PowerSeries.X ^ 0 * 1) := by rw [hraw]
      _ = N13 := by dsimp [N13]; ring
  let D12 : ℚ⟦X⟧ :=
    1 + PowerSeries.C (-(10 * p + 3) / B7) * PowerSeries.X +
      (PowerSeries.C (-5 * p * B6 / B7) * PowerSeries.X ^ 4 +
        PowerSeries.C (10 * p * (10 * p + 3) / B7) * PowerSeries.X ^ 5) * F₀
  have hD12 : (1 + PowerSeries.C b12 * PowerSeries.X) * D13 - PowerSeries.X ^ 2 * N13 = D12 := by
    have hq2 : -5 * p * B7 - c13 = 0 := by dsimp [c13]; ring
    have hq3 : -5 * p * (10 * p + 3) + b12 * (-5 * p * B7) = 0 := by
      dsimp [b12]; field_simp [hB7']; ring
    have hq4 : -10 * p + b12 * (-5 * p * (10 * p + 3)) = -5 * p * B6 / B7 := by
      dsimp [b12]; field_simp [hB7']; dsimp [B6, B7, F5_B6, F5_B7]; ring
    have hq5 : b12 * (-10 * p) = 10 * p * (10 * p + 3) / B7 := by
      dsimp [b12]; field_simp [hB7']
    dsimp [D13, N13, D12]
    calc
      (1 + PowerSeries.C b12 * PowerSeries.X) *
          (1 + (PowerSeries.C (-5 * p * B7) * PowerSeries.X ^ 2 +
            PowerSeries.C (-5 * p * (10 * p + 3)) * PowerSeries.X ^ 3 +
            PowerSeries.C (-10 * p) * PowerSeries.X ^ 4) * F₀) -
          PowerSeries.X ^ 2 * (PowerSeries.C c13 * F₀)
        = 1 + PowerSeries.C b12 * PowerSeries.X +
            ((PowerSeries.C (-5 * p * B7) - PowerSeries.C c13) * PowerSeries.X ^ 2 +
              (PowerSeries.C (-5 * p * (10 * p + 3)) +
                PowerSeries.C b12 * PowerSeries.C (-5 * p * B7)) * PowerSeries.X ^ 3 +
              (PowerSeries.C (-10 * p) +
                PowerSeries.C b12 * PowerSeries.C (-5 * p * (10 * p + 3))) * PowerSeries.X ^ 4 +
              (PowerSeries.C b12 * PowerSeries.C (-10 * p)) * PowerSeries.X ^ 5) * F₀ := by ring
      _ = 1 + PowerSeries.C (-(10 * p + 3) / B7) * PowerSeries.X +
            (PowerSeries.C (-5 * p * B6 / B7) * PowerSeries.X ^ 4 +
              PowerSeries.C (10 * p * (10 * p + 3) / B7) * PowerSeries.X ^ 5) * F₀ := by
          simp only [hC, hCadd, hCsub, hq2, hq3, hq4, hq5, map_zero, zero_mul, zero_add, b12]
  have h12 : F5_step12 p * D12 = PowerSeries.C c12 * D13 := by
    have hraw := tauPrev_mul_denom 0 c12 (uL := 1 + PowerSeries.C b12 * PowerSeries.X)
      (G := F5_step13 p) (D_next := D13) (N_next := N13) (by simp) h13
    change F5_step12 p * ((1 + PowerSeries.C b12 * PowerSeries.X) * D13 -
      PowerSeries.X ^ (0 + 2) * N13) = PowerSeries.C c12 * PowerSeries.X ^ 0 * D13 at hraw
    simpa [hD12] using hraw
  let D11 : ℚ⟦X⟧ :=
    1 + PowerSeries.C (2 * (10 * p + 3) / B6) * PowerSeries.X +
      PowerSeries.C (-4 / B6) * PowerSeries.X ^ 2 +
      PowerSeries.C (40 * p / B6) * PowerSeries.X ^ 6 * F₀
  have hD11 :
      (1 + PowerSeries.C b11 * PowerSeries.X) * D12 -
        PowerSeries.X ^ 2 * (PowerSeries.C c12 * D13) = D11 := by
    let u12_1 := -(10 * p + 3) / B7
    let v12_4 := -5 * p * B6 / B7
    let v12_5 := 10 * p * (10 * p + 3) / B7
    have hu1 : u12_1 + b11 = 2 * (10 * p + 3) / B6 := by
      dsimp [u12_1, b11]; field_simp [hB6', hB7']; ring
    have hu2 : b11 * u12_1 - c12 = -4 / B6 := by
      dsimp [u12_1, b11, c12]; field_simp [hB6', hB7']; dsimp [B6, B7, F5_B6, F5_B7]; ring
    have hv4 : v12_4 - c12 * (-5 * p * B7) = 0 := by
      dsimp [v12_4, c12]; field_simp [hB7']; ring
    have hv5 : v12_5 + b11 * v12_4 - c12 * (-5 * p * (10 * p + 3)) = 0 := by
      dsimp [v12_5, v12_4, b11, c12]; field_simp [hB6', hB7']; ring
    have hv6 : b11 * v12_5 - c12 * (-10 * p) = 40 * p / B6 := by
      dsimp [v12_5, b11, c12]; field_simp [hB6', hB7']; dsimp [B6, B7, F5_B6, F5_B7]; ring
    change (1 + PowerSeries.C b11 * PowerSeries.X) *
        (1 + PowerSeries.C u12_1 * PowerSeries.X +
          (PowerSeries.C v12_4 * PowerSeries.X ^ 4 +
            PowerSeries.C v12_5 * PowerSeries.X ^ 5) * F₀) -
      PowerSeries.X ^ 2 * (PowerSeries.C c12 *
        (1 + (PowerSeries.C (-5 * p * B7) * PowerSeries.X ^ 2 +
          PowerSeries.C (-5 * p * (10 * p + 3)) * PowerSeries.X ^ 3 +
          PowerSeries.C (-10 * p) * PowerSeries.X ^ 4) * F₀)) = D11
    calc
      (1 + PowerSeries.C b11 * PowerSeries.X) *
          (1 + PowerSeries.C u12_1 * PowerSeries.X +
            (PowerSeries.C v12_4 * PowerSeries.X ^ 4 +
              PowerSeries.C v12_5 * PowerSeries.X ^ 5) * F₀) -
        PowerSeries.X ^ 2 * (PowerSeries.C c12 *
          (1 + (PowerSeries.C (-5 * p * B7) * PowerSeries.X ^ 2 +
            PowerSeries.C (-5 * p * (10 * p + 3)) * PowerSeries.X ^ 3 +
            PowerSeries.C (-10 * p) * PowerSeries.X ^ 4) * F₀))
        = 1 + (PowerSeries.C u12_1 + PowerSeries.C b11) * PowerSeries.X +
            (PowerSeries.C b11 * PowerSeries.C u12_1 - PowerSeries.C c12) * PowerSeries.X ^ 2 +
            ((PowerSeries.C v12_4 - PowerSeries.C c12 * PowerSeries.C (-5 * p * B7)) *
                PowerSeries.X ^ 4 +
              (PowerSeries.C v12_5 + PowerSeries.C b11 * PowerSeries.C v12_4 -
                PowerSeries.C c12 * PowerSeries.C (-5 * p * (10 * p + 3))) * PowerSeries.X ^ 5 +
              (PowerSeries.C b11 * PowerSeries.C v12_5 -
                PowerSeries.C c12 * PowerSeries.C (-10 * p)) * PowerSeries.X ^ 6) * F₀ := by ring
      _ = D11 := by
          simp only [hC, hCadd, hCsub, hu1, hu2, hv4, hv5, hv6, map_zero, zero_mul, zero_add, D11]
  have h11 : F5_step11 p * D11 = PowerSeries.C c11 * D12 := by
    have hraw := tauPrev_mul_denom 0 c11 (uL := 1 + PowerSeries.C b11 * PowerSeries.X)
      (G := F5_step12 p) (D_next := D12) (N_next := PowerSeries.C c12 * D13) (by simp) h12
    change F5_step11 p * ((1 + PowerSeries.C b11 * PowerSeries.X) * D12 -
      PowerSeries.X ^ (0 + 2) * (PowerSeries.C c12 * D13)) =
      PowerSeries.C c11 * PowerSeries.X ^ 0 * D12 at hraw
    simpa [hD11] using hraw
  have hD10 :
      (1 + PowerSeries.C b10 * PowerSeries.X) * D11 -
        PowerSeries.X ^ 2 * (PowerSeries.C c11 * D12) = 1 := by
    let u11_1 := 2 * (10 * p + 3) / B6
    let u11_2 := -4 / B6
    let v11_6 := 40 * p / B6
    let u12_1 := -(10 * p + 3) / B7
    let v12_4 := -5 * p * B6 / B7
    let v12_5 := 10 * p * (10 * p + 3) / B7
    have hu1 : u11_1 + b10 = 0 := by dsimp [u11_1, b10]; ring
    have hu2 : u11_2 + b10 * u11_1 - c11 = 0 := by
      dsimp [u11_2, u11_1, b10, c11]; field_simp [hB6']; dsimp [B6, B7, F5_B6, F5_B7]; ring
    have hu3 : b10 * u11_2 - c11 * u12_1 = 0 := by
      dsimp [u11_2, b10, c11, u12_1]; field_simp [hB6', hB7']; ring
    have hv6 : v11_6 - c11 * v12_4 = 0 := by
      dsimp [v11_6, c11, v12_4]; field_simp [hB6', hB7']; ring
    have hv7 : b10 * v11_6 - c11 * v12_5 = 0 := by
      dsimp [v11_6, b10, c11, v12_5]; field_simp [hB6', hB7']; ring
    change (1 + PowerSeries.C b10 * PowerSeries.X) *
        (1 + PowerSeries.C u11_1 * PowerSeries.X + PowerSeries.C u11_2 * PowerSeries.X ^ 2 +
          PowerSeries.C v11_6 * PowerSeries.X ^ 6 * F₀) -
      PowerSeries.X ^ 2 * (PowerSeries.C c11 *
        (1 + PowerSeries.C u12_1 * PowerSeries.X +
          (PowerSeries.C v12_4 * PowerSeries.X ^ 4 +
            PowerSeries.C v12_5 * PowerSeries.X ^ 5) * F₀)) = 1
    calc
      (1 + PowerSeries.C b10 * PowerSeries.X) *
          (1 + PowerSeries.C u11_1 * PowerSeries.X + PowerSeries.C u11_2 * PowerSeries.X ^ 2 +
            PowerSeries.C v11_6 * PowerSeries.X ^ 6 * F₀) -
        PowerSeries.X ^ 2 * (PowerSeries.C c11 *
          (1 + PowerSeries.C u12_1 * PowerSeries.X +
            (PowerSeries.C v12_4 * PowerSeries.X ^ 4 +
              PowerSeries.C v12_5 * PowerSeries.X ^ 5) * F₀))
        = 1 + (PowerSeries.C u11_1 + PowerSeries.C b10) * PowerSeries.X +
            (PowerSeries.C u11_2 + PowerSeries.C b10 * PowerSeries.C u11_1 -
              PowerSeries.C c11) * PowerSeries.X ^ 2 +
            (PowerSeries.C b10 * PowerSeries.C u11_2 -
              PowerSeries.C c11 * PowerSeries.C u12_1) * PowerSeries.X ^ 3 +
            ((PowerSeries.C v11_6 - PowerSeries.C c11 * PowerSeries.C v12_4) * PowerSeries.X ^ 6 +
              (PowerSeries.C b10 * PowerSeries.C v11_6 -
                PowerSeries.C c11 * PowerSeries.C v12_5) * PowerSeries.X ^ 7) * F₀ := by ring
      _ = 1 := by
          simp only [hC, hCadd, hCsub, hu1, hu2, hu3, hv6, hv7, map_zero, zero_mul, add_zero]
  have h10 : F5_step10 p * 1 = PowerSeries.C c10 * D11 := by
    have hraw := tauPrev_mul_denom 0 c10 (uL := 1 + PowerSeries.C b10 * PowerSeries.X)
      (G := F5_step11 p) (D_next := D11) (N_next := PowerSeries.C c11 * D12) (by simp) h11
    change F5_step10 p * ((1 + PowerSeries.C b10 * PowerSeries.X) * D11 -
      PowerSeries.X ^ (0 + 2) * (PowerSeries.C c11 * D12)) =
      PowerSeries.C c10 * PowerSeries.X ^ 0 * D11 at hraw
    simpa [hD10] using hraw
  rw [mul_one] at h10
  rw [h10]
  have hq1 : c10 * (2 * (10 * p + 3) / B6) = (10 * p + 3) / (20 * p) := by
    dsimp [c10]; field_simp [hp0, hB6']; ring
  have hq2 : c10 * (-4 / B6) = -1 / (10 * p) := by
    dsimp [c10]; field_simp [hp0, hB6']; ring
  have hq6 : c10 * (40 * p / B6) = 1 := by
    dsimp [c10]; field_simp [hp0, hB6']
  dsimp [D11, sec2_F5_F10, F₀]
  calc
    PowerSeries.C c10 *
        (1 + PowerSeries.C (2 * (10 * p + 3) / B6) * PowerSeries.X +
          PowerSeries.C (-4 / B6) * PowerSeries.X ^ 2 +
          PowerSeries.C (40 * p / B6) * PowerSeries.X ^ 6 * motzkinPowSeries ℚ 5)
      = PowerSeries.C c10 +
          (PowerSeries.C c10 * PowerSeries.C (2 * (10 * p + 3) / B6)) * PowerSeries.X +
          (PowerSeries.C c10 * PowerSeries.C (-4 / B6)) * PowerSeries.X ^ 2 +
          (PowerSeries.C c10 * PowerSeries.C (40 * p / B6)) *
            PowerSeries.X ^ 6 * motzkinPowSeries ℚ 5 := by ring
    _ = PowerSeries.C (F5_B6 p / (40 * p)) +
          PowerSeries.C ((10 * p + 3) / (20 * p)) * PowerSeries.X +
          PowerSeries.C (-1 / (10 * p)) * PowerSeries.X ^ 2 +
          PowerSeries.X ^ 6 * motzkinPowSeries ℚ 5 := by
        simp only [hC, hq1, hq2, hq6, map_one, one_mul, c10, B6]

/-! ### Segment B (steps 6–9): $F_6^{(p)} \to \dots \to F_{10}^{(p)}$ -/

private noncomputable def F5_uL9 : ℚ⟦X⟧ :=
  1 + PowerSeries.C (-5 : ℚ) * PowerSeries.X + PowerSeries.C (5 : ℚ) * PowerSeries.X ^ 2 +
    PowerSeries.C (5 : ℚ) * PowerSeries.X ^ 3

private noncomputable def F5_step9 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 2 (-F5_B5 p / (40 * p)) F5_uL9 (sec2_F5_F10 p)

private noncomputable def F5_step8 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (-8 * F5_B4 p / F5_B5 p ^ 2)
    (1 + PowerSeries.C (2 * (10 * p - 3) / F5_B5 p) * PowerSeries.X) (F5_step9 p)

private noncomputable def F5_step7 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (F5_B5 p / F5_B4 p ^ 2)
    (1 + PowerSeries.C (-(10 * p - 3) * (2 * F5_B4 p + F5_B5 p) / (F5_B4 p * F5_B5 p)) *
      PowerSeries.X)
    (F5_step8 p)

private noncomputable def F5_step6 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (5 * p * F5_B4 p)
    (1 + PowerSeries.C ((10 * p - 3) / F5_B4 p) * PowerSeries.X) (F5_step7 p)

private theorem F5_step6_eq {p : ℚ} (k : ℕ) (hp : p = (k : ℚ) + 1) :
    F5_step6 p = sec2_F5_F6 p := by
  obtain ⟨hp0, _, _, _, _, hB4, hB5, _, _⟩ := F5_B_ne_zero k hp
  let F₀ := motzkinPowSeries ℚ 5
  have hF5 := motzkinPowSeries_functional_eq_five ℚ
  let B4 := F5_B4 p
  let B5 := F5_B5 p
  have hB4' : B4 ≠ 0 := hB4
  have hB5' : B5 ≠ 0 := hB5
  let c9 : ℚ := -B5 / (40 * p)
  let c8 : ℚ := -8 * B4 / B5 ^ 2
  let c7 : ℚ := B5 / B4 ^ 2
  let c6 : ℚ := 5 * p * B4
  let b8 : ℚ := 2 * (10 * p - 3) / B5
  let b7 : ℚ := -(10 * p - 3) * (2 * B4 + B5) / (B4 * B5)
  let b6 : ℚ := (10 * p - 3) / B4
  have hC := C_mul_C_q5
  have hCadd := C_add_C_q5
  have hCsub := C_sub_C_q5
  let D9 : ℚ⟦X⟧ :=
    1 + (PowerSeries.C (-B5 / (40 * p)) * PowerSeries.X ^ 4 +
      PowerSeries.C ((10 * p - 3) / (20 * p)) * PowerSeries.X ^ 5 +
      PowerSeries.C (1 / (10 * p)) * PowerSeries.X ^ 6) * F₀
  let N9 : ℚ⟦X⟧ := PowerSeries.C c9 * PowerSeries.X ^ 2 * F₀
  have h9 : F5_step9 p * D9 = N9 := by
    have hu9 : PowerSeries.constantCoeff F5_uL9 = 1 := by dsimp [F5_uL9]; simp
    have hraw := tauPrev_mul_denom 2 c9 (uL := F5_uL9) (G := sec2_F5_F10 p)
      (D_next := 1) (N_next := sec2_F5_F10 p) hu9 (mul_one _)
    change F5_step9 p * (F5_uL9 * 1 - PowerSeries.X ^ (2 + 2) * sec2_F5_F10 p) =
      PowerSeries.C c9 * PowerSeries.X ^ 2 * 1 at hraw
    have hmulF0 :
        F₀ * (F5_uL9 * 1 - PowerSeries.X ^ (2 + 2) * sec2_F5_F10 p) = D9 := by
      dsimp [D9, F5_uL9, sec2_F5_F10, F₀]
      have h4 : PowerSeries.C (-B5 / (40 * p)) = 5 - PowerSeries.C (F5_B6 p / (40 * p)) := by
        rw [← map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 5, ← map_sub]
        congr 1; field_simp [hp0]; dsimp [B5, F5_B5, F5_B6]; ring
      have h5 : PowerSeries.C ((10 * p - 3) / (20 * p)) =
          1 - PowerSeries.C ((10 * p + 3) / (20 * p)) := by
        rw [← map_one (PowerSeries.C : ℚ →+* ℚ⟦X⟧), ← map_sub]
        congr 1; field_simp [hp0]; ring
      have h6 : PowerSeries.C (1 / (10 * p)) = -PowerSeries.C (-1 / (10 * p)) := by
        rw [← map_neg]; congr 1; ring
      have hc5p : PowerSeries.C (5 : ℚ) = (5 : ℚ⟦X⟧) := map_ofNat _ 5
      have hc5m : PowerSeries.C (-5 : ℚ) = (-5 : ℚ⟦X⟧) := by rw [← hc5p, ← map_neg]
      rw [h4, h5, h6, hc5m, hc5p]
      linear_combination hF5
    calc
      F5_step9 p * D9
        = F₀ * (F5_step9 p * (F5_uL9 * 1 - PowerSeries.X ^ (2 + 2) * sec2_F5_F10 p)) := by
            rw [← hmulF0]; ring
      _ = F₀ * (PowerSeries.C c9 * PowerSeries.X ^ 2 * 1) := by rw [hraw]
      _ = N9 := by dsimp [N9]; ring
  let D8 : ℚ⟦X⟧ :=
    1 + PowerSeries.C (2 * (10 * p - 3) / B5) * PowerSeries.X +
      (PowerSeries.C (B4 / (5 * p * B5)) * PowerSeries.X ^ 6 +
        PowerSeries.C ((10 * p - 3) / (5 * p * B5)) * PowerSeries.X ^ 7) * F₀
  have hD8 : (1 + PowerSeries.C b8 * PowerSeries.X) * D9 - PowerSeries.X ^ 2 * N9 = D8 := by
    have hq4 : -B5 / (40 * p) - c9 = 0 := by dsimp [c9]; ring
    have hq5 : (10 * p - 3) / (20 * p) + b8 * (-B5 / (40 * p)) = 0 := by
      dsimp [b8]; field_simp [hp0, hB5']; ring
    have hq6 : 1 / (10 * p) + b8 * ((10 * p - 3) / (20 * p)) = B4 / (5 * p * B5) := by
      dsimp [b8]; field_simp [hp0, hB5']; dsimp [B4, B5, F5_B4, F5_B5]; ring
    have hq7 : b8 * (1 / (10 * p)) = (10 * p - 3) / (5 * p * B5) := by
      dsimp [b8]; field_simp [hp0, hB5']; ring
    dsimp [D9, N9, D8]
    calc
      (1 + PowerSeries.C b8 * PowerSeries.X) *
          (1 + (PowerSeries.C (-B5 / (40 * p)) * PowerSeries.X ^ 4 +
            PowerSeries.C ((10 * p - 3) / (20 * p)) * PowerSeries.X ^ 5 +
            PowerSeries.C (1 / (10 * p)) * PowerSeries.X ^ 6) * F₀) -
          PowerSeries.X ^ 2 * (PowerSeries.C c9 * PowerSeries.X ^ 2 * F₀)
        = 1 + PowerSeries.C b8 * PowerSeries.X +
            ((PowerSeries.C (-B5 / (40 * p)) - PowerSeries.C c9) * PowerSeries.X ^ 4 +
              (PowerSeries.C ((10 * p - 3) / (20 * p)) +
                PowerSeries.C b8 * PowerSeries.C (-B5 / (40 * p))) * PowerSeries.X ^ 5 +
              (PowerSeries.C (1 / (10 * p)) +
                PowerSeries.C b8 * PowerSeries.C ((10 * p - 3) / (20 * p))) * PowerSeries.X ^ 6 +
              (PowerSeries.C b8 * PowerSeries.C (1 / (10 * p))) * PowerSeries.X ^ 7) * F₀ := by
            ring
      _ = 1 + PowerSeries.C (2 * (10 * p - 3) / B5) * PowerSeries.X +
            (PowerSeries.C (B4 / (5 * p * B5)) * PowerSeries.X ^ 6 +
              PowerSeries.C ((10 * p - 3) / (5 * p * B5)) * PowerSeries.X ^ 7) * F₀ := by
          simp only [hC, hCadd, hCsub, hq4, hq5, hq6, hq7, map_zero, zero_mul, zero_add, b8]
  have h8 : F5_step8 p * D8 = PowerSeries.C c8 * D9 := by
    have hraw := tauPrev_mul_denom 0 c8 (uL := 1 + PowerSeries.C b8 * PowerSeries.X)
      (G := F5_step9 p) (D_next := D9) (N_next := N9) (by simp) h9
    change F5_step8 p * ((1 + PowerSeries.C b8 * PowerSeries.X) * D9 -
      PowerSeries.X ^ (0 + 2) * N9) = PowerSeries.C c8 * PowerSeries.X ^ 0 * D9 at hraw
    simpa [hD8] using hraw
  let D7 : ℚ⟦X⟧ :=
    1 + PowerSeries.C (-(10 * p - 3) / B4) * PowerSeries.X +
      PowerSeries.C (2 / B4) * PowerSeries.X ^ 2 +
      PowerSeries.C (1 / (5 * p * B4)) * PowerSeries.X ^ 8 * F₀
  have hD7 :
      (1 + PowerSeries.C b7 * PowerSeries.X) * D8 -
        PowerSeries.X ^ 2 * (PowerSeries.C c8 * D9) = D7 := by
    let u8_1 := 2 * (10 * p - 3) / B5
    let v8_6 := B4 / (5 * p * B5)
    let v8_7 := (10 * p - 3) / (5 * p * B5)
    have hu1 : u8_1 + b7 = -(10 * p - 3) / B4 := by
      dsimp [u8_1, b7]; field_simp [hB4', hB5']; ring
    have hu2 : b7 * u8_1 - c8 = 2 / B4 := by
      dsimp [u8_1, b7, c8]; field_simp [hB4', hB5']; dsimp [B4, B5, F5_B4, F5_B5]; ring
    have hv6 : v8_6 - c8 * (-B5 / (40 * p)) = 0 := by
      dsimp [v8_6, c8]; field_simp [hp0, hB5']; ring
    have hv7 : v8_7 + b7 * v8_6 - c8 * ((10 * p - 3) / (20 * p)) = 0 := by
      dsimp [v8_7, v8_6, b7, c8]; field_simp [hp0, hB4', hB5']; ring
    have hv8 : b7 * v8_7 - c8 * (1 / (10 * p)) = 1 / (5 * p * B4) := by
      dsimp [v8_7, b7, c8]; field_simp [hp0, hB4', hB5']; dsimp [B4, B5, F5_B4, F5_B5]; ring
    change (1 + PowerSeries.C b7 * PowerSeries.X) *
        (1 + PowerSeries.C u8_1 * PowerSeries.X +
          (PowerSeries.C v8_6 * PowerSeries.X ^ 6 + PowerSeries.C v8_7 * PowerSeries.X ^ 7) * F₀) -
      PowerSeries.X ^ 2 * (PowerSeries.C c8 *
        (1 + (PowerSeries.C (-B5 / (40 * p)) * PowerSeries.X ^ 4 +
          PowerSeries.C ((10 * p - 3) / (20 * p)) * PowerSeries.X ^ 5 +
          PowerSeries.C (1 / (10 * p)) * PowerSeries.X ^ 6) * F₀)) = D7
    calc
      (1 + PowerSeries.C b7 * PowerSeries.X) *
          (1 + PowerSeries.C u8_1 * PowerSeries.X +
            (PowerSeries.C v8_6 * PowerSeries.X ^ 6 +
              PowerSeries.C v8_7 * PowerSeries.X ^ 7) * F₀) -
        PowerSeries.X ^ 2 * (PowerSeries.C c8 *
          (1 + (PowerSeries.C (-B5 / (40 * p)) * PowerSeries.X ^ 4 +
            PowerSeries.C ((10 * p - 3) / (20 * p)) * PowerSeries.X ^ 5 +
            PowerSeries.C (1 / (10 * p)) * PowerSeries.X ^ 6) * F₀))
        = 1 + (PowerSeries.C u8_1 + PowerSeries.C b7) * PowerSeries.X +
            (PowerSeries.C b7 * PowerSeries.C u8_1 - PowerSeries.C c8) * PowerSeries.X ^ 2 +
            ((PowerSeries.C v8_6 - PowerSeries.C c8 * PowerSeries.C (-B5 / (40 * p))) *
                PowerSeries.X ^ 6 +
              (PowerSeries.C v8_7 + PowerSeries.C b7 * PowerSeries.C v8_6 -
                PowerSeries.C c8 * PowerSeries.C ((10 * p - 3) / (20 * p))) * PowerSeries.X ^ 7 +
              (PowerSeries.C b7 * PowerSeries.C v8_7 -
                PowerSeries.C c8 * PowerSeries.C (1 / (10 * p))) * PowerSeries.X ^ 8) * F₀ := by
            ring
      _ = D7 := by
          simp only [hC, hCadd, hCsub, hu1, hu2, hv6, hv7, hv8, map_zero, zero_mul, zero_add, D7]
  have h7 : F5_step7 p * D7 = PowerSeries.C c7 * D8 := by
    have hraw := tauPrev_mul_denom 0 c7 (uL := 1 + PowerSeries.C b7 * PowerSeries.X)
      (G := F5_step8 p) (D_next := D8) (N_next := PowerSeries.C c8 * D9) (by simp) h8
    change F5_step7 p * ((1 + PowerSeries.C b7 * PowerSeries.X) * D8 -
      PowerSeries.X ^ (0 + 2) * (PowerSeries.C c8 * D9)) =
      PowerSeries.C c7 * PowerSeries.X ^ 0 * D8 at hraw
    simpa [hD7] using hraw
  have hD6 :
      (1 + PowerSeries.C b6 * PowerSeries.X) * D7 -
        PowerSeries.X ^ 2 * (PowerSeries.C c7 * D8) = 1 := by
    let u7_1 := -(10 * p - 3) / B4
    let u7_2 := 2 / B4
    let v7_8 := 1 / (5 * p * B4)
    let u8_1 := 2 * (10 * p - 3) / B5
    let v8_6 := B4 / (5 * p * B5)
    let v8_7 := (10 * p - 3) / (5 * p * B5)
    have hu1 : u7_1 + b6 = 0 := by dsimp [u7_1, b6]; ring
    have hu2 : u7_2 + b6 * u7_1 - c7 = 0 := by
      dsimp [u7_2, u7_1, b6, c7]; field_simp [hB4']; dsimp [B4, B5, F5_B4, F5_B5]; ring
    have hu3 : b6 * u7_2 - c7 * u8_1 = 0 := by
      dsimp [u7_2, b6, c7, u8_1]; field_simp [hB4', hB5']; ring
    have hv8 : v7_8 - c7 * v8_6 = 0 := by
      dsimp [v7_8, c7, v8_6]; field_simp [hp0, hB4', hB5']; ring
    have hv9 : b6 * v7_8 - c7 * v8_7 = 0 := by
      dsimp [v7_8, b6, c7, v8_7]; field_simp [hp0, hB4', hB5']; ring
    change (1 + PowerSeries.C b6 * PowerSeries.X) *
        (1 + PowerSeries.C u7_1 * PowerSeries.X + PowerSeries.C u7_2 * PowerSeries.X ^ 2 +
          PowerSeries.C v7_8 * PowerSeries.X ^ 8 * F₀) -
      PowerSeries.X ^ 2 * (PowerSeries.C c7 *
        (1 + PowerSeries.C u8_1 * PowerSeries.X +
          (PowerSeries.C v8_6 * PowerSeries.X ^ 6 +
            PowerSeries.C v8_7 * PowerSeries.X ^ 7) * F₀)) = 1
    calc
      (1 + PowerSeries.C b6 * PowerSeries.X) *
          (1 + PowerSeries.C u7_1 * PowerSeries.X + PowerSeries.C u7_2 * PowerSeries.X ^ 2 +
            PowerSeries.C v7_8 * PowerSeries.X ^ 8 * F₀) -
        PowerSeries.X ^ 2 * (PowerSeries.C c7 *
          (1 + PowerSeries.C u8_1 * PowerSeries.X +
            (PowerSeries.C v8_6 * PowerSeries.X ^ 6 +
              PowerSeries.C v8_7 * PowerSeries.X ^ 7) * F₀))
        = 1 + (PowerSeries.C u7_1 + PowerSeries.C b6) * PowerSeries.X +
            (PowerSeries.C u7_2 + PowerSeries.C b6 * PowerSeries.C u7_1 -
              PowerSeries.C c7) * PowerSeries.X ^ 2 +
            (PowerSeries.C b6 * PowerSeries.C u7_2 -
              PowerSeries.C c7 * PowerSeries.C u8_1) * PowerSeries.X ^ 3 +
            ((PowerSeries.C v7_8 - PowerSeries.C c7 * PowerSeries.C v8_6) * PowerSeries.X ^ 8 +
              (PowerSeries.C b6 * PowerSeries.C v7_8 -
                PowerSeries.C c7 * PowerSeries.C v8_7) * PowerSeries.X ^ 9) * F₀ := by ring
      _ = 1 := by
          simp only [hC, hCadd, hCsub, hu1, hu2, hu3, hv8, hv9, map_zero, zero_mul, add_zero]
  have h6 : F5_step6 p * 1 = PowerSeries.C c6 * D7 := by
    have hraw := tauPrev_mul_denom 0 c6 (uL := 1 + PowerSeries.C b6 * PowerSeries.X)
      (G := F5_step7 p) (D_next := D7) (N_next := PowerSeries.C c7 * D8) (by simp) h7
    change F5_step6 p * ((1 + PowerSeries.C b6 * PowerSeries.X) * D7 -
      PowerSeries.X ^ (0 + 2) * (PowerSeries.C c7 * D8)) =
      PowerSeries.C c6 * PowerSeries.X ^ 0 * D7 at hraw
    simpa [hD6] using hraw
  rw [mul_one] at h6
  rw [h6]
  have hq1 : c6 * (-(10 * p - 3) / B4) = -5 * p * (10 * p - 3) := by
    dsimp [c6]; field_simp [hB4']
  have hq2 : c6 * (2 / B4) = 10 * p := by
    dsimp [c6]; field_simp [hB4']; ring
  have hq8 : c6 * (1 / (5 * p * B4)) = 1 := by
    dsimp [c6]; field_simp [hp0, hB4']
  dsimp [D7, sec2_F5_F6, F₀]
  calc
    PowerSeries.C c6 *
        (1 + PowerSeries.C (-(10 * p - 3) / B4) * PowerSeries.X +
          PowerSeries.C (2 / B4) * PowerSeries.X ^ 2 +
          PowerSeries.C (1 / (5 * p * B4)) * PowerSeries.X ^ 8 * motzkinPowSeries ℚ 5)
      = PowerSeries.C c6 +
          (PowerSeries.C c6 * PowerSeries.C (-(10 * p - 3) / B4)) * PowerSeries.X +
          (PowerSeries.C c6 * PowerSeries.C (2 / B4)) * PowerSeries.X ^ 2 +
          (PowerSeries.C c6 * PowerSeries.C (1 / (5 * p * B4))) *
            PowerSeries.X ^ 8 * motzkinPowSeries ℚ 5 := by ring
    _ = PowerSeries.C (5 * p * F5_B4 p) + PowerSeries.C (-5 * p * (10 * p - 3)) * PowerSeries.X +
          PowerSeries.C (10 * p) * PowerSeries.X ^ 2 +
          PowerSeries.X ^ 8 * motzkinPowSeries ℚ 5 := by
        simp only [hC, hq1, hq2, hq8, map_one, one_mul, c6, B4]

/-! ### Segment A (steps 1–5): $F_1^{(p)} \to \dots \to F_6^{(p)}$ -/

private noncomputable def F5_step5 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (-5 * (2 * p - 1) * F5_B3 p)
    (1 + PowerSeries.C (-5 : ℚ) * PowerSeries.X) (sec2_F5_F6 p)

private noncomputable def F5_step4 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (F5_B2 p / F5_B3 p ^ 2)
    (1 + PowerSeries.C ((5 * p + 1) / F5_B3 p) * PowerSeries.X) (F5_step5 p)

private noncomputable def F5_step3 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (-F5_B1 p * F5_B3 p / (25 * (2 * p - 1) ^ 2 * F5_B2 p ^ 2))
    (1 + PowerSeries.C ((F5_B3 p ^ 2 - 5 * (2 * p - 1) * (5 * p + 1) *
        (F5_B2 p + F5_B3 p)) / (5 * (2 * p - 1) * F5_B2 p * F5_B3 p)) * PowerSeries.X)
    (F5_step4 p)

private noncomputable def F5_step2 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (F5_B2 p / F5_B1 p ^ 2)
    (1 + PowerSeries.C ((5 * (2 * p - 1) * (5 * p - 6) * (F5_B1 p + F5_B2 p) -
        F5_B1 p ^ 2) / (5 * (2 * p - 1) * F5_B1 p * F5_B2 p)) * PowerSeries.X)
    (F5_step3 p)

private noncomputable def F5_step1 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (5 * (2 * p - 1) * F5_B1 p)
    (1 + PowerSeries.C (-(5 * p - 6) / F5_B1 p) * PowerSeries.X) (F5_step2 p)

private theorem F5_step1_eq {p : ℚ} (k : ℕ) (hp : p = (k : ℚ) + 1) :
    F5_step1 p = sec2_F5_F1 p := by
  obtain ⟨_, hp2m1, hB1, hB2, hB3, _, _, _, _⟩ := F5_B_ne_zero k hp
  let F₀ := motzkinPowSeries ℚ 5
  have hF5 := motzkinPowSeries_functional_eq_five ℚ
  let B1 := F5_B1 p
  let B2 := F5_B2 p
  let B3 := F5_B3 p
  have hB1' : B1 ≠ 0 := hB1
  have hB2' : B2 ≠ 0 := hB2
  have hB3' : B3 ≠ 0 := hB3
  let c5 : ℚ := -5 * (2 * p - 1) * B3
  let c4 : ℚ := B2 / B3 ^ 2
  let c3 : ℚ := -B1 * B3 / (25 * (2 * p - 1) ^ 2 * B2 ^ 2)
  let c2 : ℚ := B2 / B1 ^ 2
  let c1 : ℚ := 5 * (2 * p - 1) * B1
  let b4 : ℚ := (5 * p + 1) / B3
  let b3 : ℚ := (B3 ^ 2 - 5 * (2 * p - 1) * (5 * p + 1) * (B2 + B3)) /
    (5 * (2 * p - 1) * B2 * B3)
  let b2 : ℚ := (5 * (2 * p - 1) * (5 * p - 6) * (B1 + B2) - B1 ^ 2) /
    (5 * (2 * p - 1) * B1 * B2)
  let b1 : ℚ := -(5 * p - 6) / B1
  have hC := C_mul_C_q5
  have hCadd := C_add_C_q5
  have hCsub := C_sub_C_q5
  let D5 : ℚ⟦X⟧ :=
    1 + (PowerSeries.C (-5 * (2 * p - 1) * B3) * PowerSeries.X ^ 2 +
      PowerSeries.C (5 * (2 * p - 1) * (5 * p + 1)) * PowerSeries.X ^ 3 +
      PowerSeries.C (-5 * (2 * p - 1)) * PowerSeries.X ^ 4 + PowerSeries.X ^ 5) * F₀
  let N5 : ℚ⟦X⟧ := PowerSeries.C c5 * F₀
  have h5 : F5_step5 p * D5 = N5 := by
    have hraw := tauPrev_mul_denom 0 c5 (uL := 1 + PowerSeries.C (-5 : ℚ) * PowerSeries.X)
      (G := sec2_F5_F6 p) (D_next := 1) (N_next := sec2_F5_F6 p) (by simp) (mul_one _)
    change F5_step5 p * ((1 + PowerSeries.C (-5 : ℚ) * PowerSeries.X) * 1 -
      PowerSeries.X ^ (0 + 2) * sec2_F5_F6 p) =
      PowerSeries.C c5 * PowerSeries.X ^ 0 * 1 at hraw
    have hmulF0 :
        F₀ * ((1 + PowerSeries.C (-5 : ℚ) * PowerSeries.X) * 1 -
          PowerSeries.X ^ (0 + 2) * sec2_F5_F6 p) = D5 := by
      dsimp [D5, sec2_F5_F6, F₀]
      have h2 : PowerSeries.C (-5 * (2 * p - 1) * B3) = -5 - PowerSeries.C (5 * p * F5_B4 p) := by
        rw [← map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 5, ← map_neg, ← map_sub]
        congr 1; dsimp [B3, F5_B3, F5_B4]; ring
      have h3 : PowerSeries.C (5 * (2 * p - 1) * (5 * p + 1)) =
          -5 - PowerSeries.C (-5 * p * (10 * p - 3)) := by
        rw [← map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 5, ← map_neg, ← map_sub]
        congr 1; ring
      have h4 : PowerSeries.C (-5 * (2 * p - 1)) = 5 - PowerSeries.C (10 * p) := by
        rw [← map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 5, ← map_sub]
        congr 1; ring
      have hc5 : PowerSeries.C (-5 : ℚ) = (-5 : ℚ⟦X⟧) := by
        rw [← map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 5, ← map_neg]
      rw [h2, h3, h4, hc5]
      linear_combination hF5
    calc
      F5_step5 p * D5
        = F₀ * (F5_step5 p * ((1 + PowerSeries.C (-5 : ℚ) * PowerSeries.X) * 1 -
            PowerSeries.X ^ (0 + 2) * sec2_F5_F6 p)) := by rw [← hmulF0]; ring
      _ = F₀ * (PowerSeries.C c5 * PowerSeries.X ^ 0 * 1) := by rw [hraw]
      _ = N5 := by dsimp [N5]; ring
  let D4 : ℚ⟦X⟧ :=
    1 + PowerSeries.C ((5 * p + 1) / B3) * PowerSeries.X +
      (PowerSeries.C (-5 * (2 * p - 1) * B2 / B3) * PowerSeries.X ^ 4 +
        PowerSeries.C (4 / B3) * PowerSeries.X ^ 5 +
        PowerSeries.C ((5 * p + 1) / B3) * PowerSeries.X ^ 6) * F₀
  have hD4 : (1 + PowerSeries.C b4 * PowerSeries.X) * D5 - PowerSeries.X ^ 2 * N5 = D4 := by
    have hq2 : -5 * (2 * p - 1) * B3 - c5 = 0 := by dsimp [c5]; ring
    have hq3 : 5 * (2 * p - 1) * (5 * p + 1) + b4 * (-5 * (2 * p - 1) * B3) = 0 := by
      dsimp [b4]; field_simp [hB3']; ring
    have hq4 : -5 * (2 * p - 1) + b4 * (5 * (2 * p - 1) * (5 * p + 1)) =
        -5 * (2 * p - 1) * B2 / B3 := by
      dsimp [b4]; field_simp [hB3']; dsimp [B2, B3, F5_B2, F5_B3]; ring
    have hq5 : 1 + b4 * (-5 * (2 * p - 1)) = 4 / B3 := by
      dsimp [b4]; field_simp [hB3']; dsimp [B3, F5_B3]; ring
    have h1 : (1 : ℚ⟦X⟧) = PowerSeries.C (1 : ℚ) := (map_one _).symm
    dsimp [D5, N5, D4]
    calc
      (1 + PowerSeries.C b4 * PowerSeries.X) *
          (1 + (PowerSeries.C (-5 * (2 * p - 1) * B3) * PowerSeries.X ^ 2 +
            PowerSeries.C (5 * (2 * p - 1) * (5 * p + 1)) * PowerSeries.X ^ 3 +
            PowerSeries.C (-5 * (2 * p - 1)) * PowerSeries.X ^ 4 + PowerSeries.X ^ 5) * F₀) -
          PowerSeries.X ^ 2 * (PowerSeries.C c5 * F₀)
        = 1 + PowerSeries.C b4 * PowerSeries.X +
            ((PowerSeries.C (-5 * (2 * p - 1) * B3) - PowerSeries.C c5) * PowerSeries.X ^ 2 +
              (PowerSeries.C (5 * (2 * p - 1) * (5 * p + 1)) +
                PowerSeries.C b4 * PowerSeries.C (-5 * (2 * p - 1) * B3)) * PowerSeries.X ^ 3 +
              (PowerSeries.C (-5 * (2 * p - 1)) +
                PowerSeries.C b4 * PowerSeries.C (5 * (2 * p - 1) * (5 * p + 1))) *
                PowerSeries.X ^ 4 +
              (PowerSeries.C (1 : ℚ) + PowerSeries.C b4 * PowerSeries.C (-5 * (2 * p - 1))) *
                PowerSeries.X ^ 5 +
              PowerSeries.C b4 * PowerSeries.X ^ 6) * F₀ := by rw [← h1]; ring
      _ = 1 + PowerSeries.C ((5 * p + 1) / B3) * PowerSeries.X +
            (PowerSeries.C (-5 * (2 * p - 1) * B2 / B3) * PowerSeries.X ^ 4 +
              PowerSeries.C (4 / B3) * PowerSeries.X ^ 5 +
              PowerSeries.C ((5 * p + 1) / B3) * PowerSeries.X ^ 6) * F₀ := by
          simp only [hC, hCadd, hCsub, hq2, hq3, hq4, hq5, map_zero, zero_mul, zero_add, b4]
  have h4 : F5_step4 p * D4 = PowerSeries.C c4 * D5 := by
    have hraw := tauPrev_mul_denom 0 c4 (uL := 1 + PowerSeries.C b4 * PowerSeries.X)
      (G := F5_step5 p) (D_next := D5) (N_next := N5) (by simp) h5
    change F5_step4 p * ((1 + PowerSeries.C b4 * PowerSeries.X) * D5 -
      PowerSeries.X ^ (0 + 2) * N5) = PowerSeries.C c4 * PowerSeries.X ^ 0 * D5 at hraw
    simpa [hD4] using hraw
  let D3 : ℚ⟦X⟧ :=
    1 + PowerSeries.C (4 / (5 * (2 * p - 1) * B2)) * PowerSeries.X +
      PowerSeries.C (-(5 * p - 6) / (5 * (2 * p - 1) * B2)) * PowerSeries.X ^ 2 +
      (PowerSeries.C (B1 / (5 * (2 * p - 1) * B2)) * PowerSeries.X ^ 6 +
        PowerSeries.C (-(5 * p - 6) / (5 * (2 * p - 1) * B2)) * PowerSeries.X ^ 7) * F₀
  have hp2m1' : -1 + p * 2 ≠ 0 := by linarith
  have hp2m1_sq : 1 - p * 4 + p ^ 2 * 4 ≠ 0 := by
    have : 1 - p * 4 + p ^ 2 * 4 = (2 * p - 1) ^ 2 := by ring
    rw [this]; exact pow_ne_zero 2 hp2m1
  have hD3 :
      (1 + PowerSeries.C b3 * PowerSeries.X) * D4 -
        PowerSeries.X ^ 2 * (PowerSeries.C c4 * D5) = D3 := by
    let u4_1 := (5 * p + 1) / B3
    let v4_4 := -5 * (2 * p - 1) * B2 / B3
    let v4_5 := 4 / B3
    let v4_6 := (5 * p + 1) / B3
    have hu1 : u4_1 + b3 = 4 / (5 * (2 * p - 1) * B2) := by
      have hd1 : 5 * (2 * p - 1) * B2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hp2m1) hB2'
      have hd : 5 * (2 * p - 1) * B2 * B3 ≠ 0 := mul_ne_zero hd1 hB3'
      apply mul_right_cancel₀ hd
      dsimp [u4_1, b3]
      rw [add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hd, div_mul_eq_mul_div]
      rw [show (5 * p + 1) * (5 * (2 * p - 1) * B2 * B3) / B3 =
          (5 * p + 1) * (5 * (2 * p - 1) * B2) from by
        rw [show (5 * p + 1) * (5 * (2 * p - 1) * B2 * B3) =
            (5 * p + 1) * (5 * (2 * p - 1) * B2) * B3 by ring, mul_div_cancel_right₀ _ hB3']]
      rw [show 4 * (5 * (2 * p - 1) * B2 * B3) / (5 * (2 * p - 1) * B2) = 4 * B3 from by
        rw [show 4 * (5 * (2 * p - 1) * B2 * B3) =
            4 * B3 * (5 * (2 * p - 1) * B2) by ring, mul_div_cancel_right₀ _ hd1]]
      dsimp [B2, B3, F5_B2, F5_B3]; ring
    have hu2 : b3 * u4_1 - c4 = -(5 * p - 6) / (5 * (2 * p - 1) * B2) := by
      dsimp [u4_1, b3, c4]; field_simp [hp2m1, hp2m1', hB2', hB3']
      dsimp [B2, B3, F5_B2, F5_B3]; ring
    have hv4 : v4_4 - c4 * (-5 * (2 * p - 1) * B3) = 0 := by
      dsimp [v4_4, c4]; field_simp [hB3']; ring
    have hv5 : v4_5 + b3 * v4_4 - c4 * (5 * (2 * p - 1) * (5 * p + 1)) = 0 := by
      dsimp [v4_5, v4_4, b3, c4]; field_simp [hp2m1, hp2m1', hB2', hB3']
      dsimp [B2, B3, F5_B2, F5_B3]; ring
    have hv6 : v4_6 + b3 * v4_5 - c4 * (-5 * (2 * p - 1)) = B1 / (5 * (2 * p - 1) * B2) := by
      have hd1 : 5 * (2 * p - 1) * B2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hp2m1) hB2'
      have hd : 5 * (2 * p - 1) * B2 * B3 ^ 2 ≠ 0 := mul_ne_zero hd1 (pow_ne_zero 2 hB3')
      apply mul_right_cancel₀ hd
      dsimp [v4_6, v4_5, b3, c4]
      rw [sub_mul, add_mul, div_mul_div_comm, div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
      rw [show (5 * p + 1) * (5 * (2 * p - 1) * B2 * B3 ^ 2) / B3 =
          (5 * p + 1) * (5 * (2 * p - 1) * B2 * B3) from by
        rw [show (5 * p + 1) * (5 * (2 * p - 1) * B2 * B3 ^ 2) =
            (5 * p + 1) * (5 * (2 * p - 1) * B2 * B3) * B3 by ring, mul_div_cancel_right₀ _ hB3']]
      rw [show (B3 ^ 2 - 5 * (2 * p - 1) * (5 * p + 1) * (B2 + B3)) * 4 *
          (5 * (2 * p - 1) * B2 * B3 ^ 2) / (5 * (2 * p - 1) * B2 * B3 * B3) =
          (B3 ^ 2 - 5 * (2 * p - 1) * (5 * p + 1) * (B2 + B3)) * 4 from by
        rw [show 5 * (2 * p - 1) * B2 * B3 * B3 = 5 * (2 * p - 1) * B2 * B3 ^ 2 by ring,
          mul_div_cancel_right₀ _ hd]]
      rw [show B2 * (-5 * (2 * p - 1)) * (5 * (2 * p - 1) * B2 * B3 ^ 2) / B3 ^ 2 =
          B2 * (-5 * (2 * p - 1)) * (5 * (2 * p - 1) * B2) from by
        rw [show B2 * (-5 * (2 * p - 1)) * (5 * (2 * p - 1) * B2 * B3 ^ 2) =
            B2 * (-5 * (2 * p - 1)) * (5 * (2 * p - 1) * B2) * B3 ^ 2 by ring,
          mul_div_cancel_right₀ _ (pow_ne_zero 2 hB3')]]
      rw [show B1 * (5 * (2 * p - 1) * B2 * B3 ^ 2) / (5 * (2 * p - 1) * B2) = B1 * B3 ^ 2 from by
        rw [show B1 * (5 * (2 * p - 1) * B2 * B3 ^ 2) =
            B1 * B3 ^ 2 * (5 * (2 * p - 1) * B2) by ring, mul_div_cancel_right₀ _ hd1]]
      dsimp [B1, B2, B3, F5_B1, F5_B2, F5_B3]; ring
    have hv7 : b3 * v4_6 - c4 = -(5 * p - 6) / (5 * (2 * p - 1) * B2) := by
      dsimp [v4_6, b3, c4]; field_simp [hp2m1, hp2m1', hB2', hB3']
      dsimp [B2, B3, F5_B2, F5_B3]; ring
    change (1 + PowerSeries.C b3 * PowerSeries.X) *
        (1 + PowerSeries.C u4_1 * PowerSeries.X +
          (PowerSeries.C v4_4 * PowerSeries.X ^ 4 + PowerSeries.C v4_5 * PowerSeries.X ^ 5 +
            PowerSeries.C v4_6 * PowerSeries.X ^ 6) * F₀) -
      PowerSeries.X ^ 2 * (PowerSeries.C c4 *
        (1 + (PowerSeries.C (-5 * (2 * p - 1) * B3) * PowerSeries.X ^ 2 +
          PowerSeries.C (5 * (2 * p - 1) * (5 * p + 1)) * PowerSeries.X ^ 3 +
          PowerSeries.C (-5 * (2 * p - 1)) * PowerSeries.X ^ 4 + PowerSeries.X ^ 5) * F₀)) = D3
    calc
      (1 + PowerSeries.C b3 * PowerSeries.X) *
          (1 + PowerSeries.C u4_1 * PowerSeries.X +
            (PowerSeries.C v4_4 * PowerSeries.X ^ 4 + PowerSeries.C v4_5 * PowerSeries.X ^ 5 +
              PowerSeries.C v4_6 * PowerSeries.X ^ 6) * F₀) -
        PowerSeries.X ^ 2 * (PowerSeries.C c4 *
          (1 + (PowerSeries.C (-5 * (2 * p - 1) * B3) * PowerSeries.X ^ 2 +
            PowerSeries.C (5 * (2 * p - 1) * (5 * p + 1)) * PowerSeries.X ^ 3 +
            PowerSeries.C (-5 * (2 * p - 1)) * PowerSeries.X ^ 4 + PowerSeries.X ^ 5) * F₀))
        = 1 + (PowerSeries.C u4_1 + PowerSeries.C b3) * PowerSeries.X +
            (PowerSeries.C b3 * PowerSeries.C u4_1 - PowerSeries.C c4) * PowerSeries.X ^ 2 +
            ((PowerSeries.C v4_4 - PowerSeries.C c4 * PowerSeries.C (-5 * (2 * p - 1) * B3)) *
                PowerSeries.X ^ 4 +
              (PowerSeries.C v4_5 + PowerSeries.C b3 * PowerSeries.C v4_4 -
                PowerSeries.C c4 * PowerSeries.C (5 * (2 * p - 1) * (5 * p + 1))) *
                PowerSeries.X ^ 5 +
              (PowerSeries.C v4_6 + PowerSeries.C b3 * PowerSeries.C v4_5 -
                PowerSeries.C c4 * PowerSeries.C (-5 * (2 * p - 1))) * PowerSeries.X ^ 6 +
              (PowerSeries.C b3 * PowerSeries.C v4_6 - PowerSeries.C c4) * PowerSeries.X ^ 7) *
              F₀ := by ring
      _ = D3 := by
          simp only [hC, hCadd, hCsub, hu1, hu2, hv4, hv5, hv6, hv7, map_zero, zero_mul,
            zero_add, D3]
  have h3 : F5_step3 p * D3 = PowerSeries.C c3 * D4 := by
    have hraw := tauPrev_mul_denom 0 c3 (uL := 1 + PowerSeries.C b3 * PowerSeries.X)
      (G := F5_step4 p) (D_next := D4) (N_next := PowerSeries.C c4 * D5) (by simp) h4
    change F5_step3 p * ((1 + PowerSeries.C b3 * PowerSeries.X) * D4 -
      PowerSeries.X ^ (0 + 2) * (PowerSeries.C c4 * D5)) =
      PowerSeries.C c3 * PowerSeries.X ^ 0 * D4 at hraw
    simpa [hD3] using hraw
  let D2 : ℚ⟦X⟧ :=
    1 + PowerSeries.C ((5 * p - 6) / B1) * PowerSeries.X +
      PowerSeries.C (1 / B1) * PowerSeries.X ^ 2 +
      PowerSeries.C (1 / (5 * (2 * p - 1) * B1)) * PowerSeries.X ^ 3 +
      PowerSeries.C (1 / (5 * (2 * p - 1) * B1)) * PowerSeries.X ^ 8 * F₀
  have hD2 :
      (1 + PowerSeries.C b2 * PowerSeries.X) * D3 -
        PowerSeries.X ^ 2 * (PowerSeries.C c3 * D4) = D2 := by
    let u4_1 := (5 * p + 1) / B3
    let v4_4 := -5 * (2 * p - 1) * B2 / B3
    let v4_5 := 4 / B3
    let v4_6 := (5 * p + 1) / B3
    let u3_1 := 4 / (5 * (2 * p - 1) * B2)
    let u3_2 := -(5 * p - 6) / (5 * (2 * p - 1) * B2)
    let v3_6 := B1 / (5 * (2 * p - 1) * B2)
    let v3_7 := -(5 * p - 6) / (5 * (2 * p - 1) * B2)
    have hu1 : u3_1 + b2 = (5 * p - 6) / B1 := by
      dsimp [u3_1, b2]; field_simp [hp2m1, hp2m1', hB1', hB2']; dsimp [B1, B2, F5_B1, F5_B2]; ring
    have hu2 : u3_2 + b2 * u3_1 - c3 = 1 / B1 := by
      have hd1 : 5 * (2 * p - 1) * B2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hp2m1) hB2'
      have hd3 : 25 * (2 * p - 1) ^ 2 * B2 ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hp2m1)) (pow_ne_zero 2 hB2')
      have hd : 25 * (2 * p - 1) ^ 2 * B1 * B2 ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hp2m1)) hB1')
          (pow_ne_zero 2 hB2')
      apply mul_right_cancel₀ hd
      dsimp [u3_2, u3_1, b2, c3]
      rw [sub_mul, add_mul, div_mul_div_comm, div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_mul_eq_mul_div, div_mul_eq_mul_div]
      rw [show -(5 * p - 6) * (25 * (2 * p - 1) ^ 2 * B1 * B2 ^ 2) / (5 * (2 * p - 1) * B2) =
          -(5 * p - 6) * (5 * (2 * p - 1) * B1 * B2) from by
        rw [show -(5 * p - 6) * (25 * (2 * p - 1) ^ 2 * B1 * B2 ^ 2) =
            -(5 * p - 6) * (5 * (2 * p - 1) * B1 * B2) * (5 * (2 * p - 1) * B2) by ring,
          mul_div_cancel_right₀ _ hd1]]
      rw [show (5 * (2 * p - 1) * (5 * p - 6) * (B1 + B2) - B1 ^ 2) * 4 *
          (25 * (2 * p - 1) ^ 2 * B1 * B2 ^ 2) /
          (5 * (2 * p - 1) * B1 * B2 * (5 * (2 * p - 1) * B2)) =
          (5 * (2 * p - 1) * (5 * p - 6) * (B1 + B2) - B1 ^ 2) * 4 from by
        rw [show 5 * (2 * p - 1) * B1 * B2 * (5 * (2 * p - 1) * B2) =
            25 * (2 * p - 1) ^ 2 * B1 * B2 ^ 2 by ring, mul_div_cancel_right₀ _ hd]]
      rw [show -B1 * B3 * (25 * (2 * p - 1) ^ 2 * B1 * B2 ^ 2) /
          (25 * (2 * p - 1) ^ 2 * B2 ^ 2) = -B1 ^ 2 * B3 from by
        rw [show -B1 * B3 * (25 * (2 * p - 1) ^ 2 * B1 * B2 ^ 2) =
            (-B1 ^ 2 * B3) * (25 * (2 * p - 1) ^ 2 * B2 ^ 2) by ring,
          mul_div_cancel_right₀ _ hd3]]
      rw [show 1 * (25 * (2 * p - 1) ^ 2 * B1 * B2 ^ 2) / B1 =
          25 * (2 * p - 1) ^ 2 * B2 ^ 2 from by
        rw [show 1 * (25 * (2 * p - 1) ^ 2 * B1 * B2 ^ 2) =
            (25 * (2 * p - 1) ^ 2 * B2 ^ 2) * B1 by ring, mul_div_cancel_right₀ _ hB1']]
      dsimp [B1, B2, B3, F5_B1, F5_B2, F5_B3]; ring
    have hu3 : b2 * u3_2 - c3 * u4_1 = 1 / (5 * (2 * p - 1) * B1) := by
      dsimp [u3_2, b2, c3, u4_1]; field_simp [hp2m1, hp2m1', hp2m1_sq, hB1', hB2', hB3']
      dsimp [B1, B2, B3, F5_B1, F5_B2, F5_B3]; ring
    have hv6 : v3_6 - c3 * v4_4 = 0 := by
      dsimp [v3_6, c3, v4_4]; field_simp [hp2m1, hB2', hB3']; ring
    have hv7 : v3_7 + b2 * v3_6 - c3 * v4_5 = 0 := by
      dsimp [v3_7, v3_6, b2, c3, v4_5]; field_simp [hp2m1, hp2m1', hp2m1_sq, hB1', hB2', hB3']
      dsimp [B1, B2, B3, F5_B1, F5_B2, F5_B3]; ring
    have hv8 : b2 * v3_7 - c3 * v4_6 = 1 / (5 * (2 * p - 1) * B1) := by
      dsimp [v3_7, b2, c3, v4_6]; field_simp [hp2m1, hp2m1', hp2m1_sq, hB1', hB2', hB3']
      dsimp [B1, B2, B3, F5_B1, F5_B2, F5_B3]; ring
    change (1 + PowerSeries.C b2 * PowerSeries.X) *
        (1 + PowerSeries.C u3_1 * PowerSeries.X + PowerSeries.C u3_2 * PowerSeries.X ^ 2 +
          (PowerSeries.C v3_6 * PowerSeries.X ^ 6 + PowerSeries.C v3_7 * PowerSeries.X ^ 7) * F₀) -
      PowerSeries.X ^ 2 * (PowerSeries.C c3 *
        (1 + PowerSeries.C u4_1 * PowerSeries.X +
          (PowerSeries.C v4_4 * PowerSeries.X ^ 4 + PowerSeries.C v4_5 * PowerSeries.X ^ 5 +
            PowerSeries.C v4_6 * PowerSeries.X ^ 6) * F₀)) = D2
    calc
      (1 + PowerSeries.C b2 * PowerSeries.X) *
          (1 + PowerSeries.C u3_1 * PowerSeries.X + PowerSeries.C u3_2 * PowerSeries.X ^ 2 +
            (PowerSeries.C v3_6 * PowerSeries.X ^ 6 +
              PowerSeries.C v3_7 * PowerSeries.X ^ 7) * F₀) -
        PowerSeries.X ^ 2 * (PowerSeries.C c3 *
          (1 + PowerSeries.C u4_1 * PowerSeries.X +
            (PowerSeries.C v4_4 * PowerSeries.X ^ 4 + PowerSeries.C v4_5 * PowerSeries.X ^ 5 +
              PowerSeries.C v4_6 * PowerSeries.X ^ 6) * F₀))
        = 1 + (PowerSeries.C u3_1 + PowerSeries.C b2) * PowerSeries.X +
            (PowerSeries.C u3_2 + PowerSeries.C b2 * PowerSeries.C u3_1 -
              PowerSeries.C c3) * PowerSeries.X ^ 2 +
            (PowerSeries.C b2 * PowerSeries.C u3_2 -
              PowerSeries.C c3 * PowerSeries.C u4_1) * PowerSeries.X ^ 3 +
            ((PowerSeries.C v3_6 - PowerSeries.C c3 * PowerSeries.C v4_4) * PowerSeries.X ^ 6 +
              (PowerSeries.C v3_7 + PowerSeries.C b2 * PowerSeries.C v3_6 -
                PowerSeries.C c3 * PowerSeries.C v4_5) * PowerSeries.X ^ 7 +
              (PowerSeries.C b2 * PowerSeries.C v3_7 -
                PowerSeries.C c3 * PowerSeries.C v4_6) * PowerSeries.X ^ 8) * F₀ := by ring
      _ = D2 := by
          simp only [hC, hCadd, hCsub, hu1, hu2, hu3, hv6, hv7, hv8, map_zero, zero_mul,
            zero_add, D2]
  have h2 : F5_step2 p * D2 = PowerSeries.C c2 * D3 := by
    have hraw := tauPrev_mul_denom 0 c2 (uL := 1 + PowerSeries.C b2 * PowerSeries.X)
      (G := F5_step3 p) (D_next := D3) (N_next := PowerSeries.C c3 * D4) (by simp) h3
    change F5_step2 p * ((1 + PowerSeries.C b2 * PowerSeries.X) * D3 -
      PowerSeries.X ^ (0 + 2) * (PowerSeries.C c3 * D4)) =
      PowerSeries.C c2 * PowerSeries.X ^ 0 * D3 at hraw
    simpa [hD2] using hraw
  have hD1 :
      (1 + PowerSeries.C b1 * PowerSeries.X) * D2 -
        PowerSeries.X ^ 2 * (PowerSeries.C c2 * D3) = 1 := by
    let u3_1 := 4 / (5 * (2 * p - 1) * B2)
    let u3_2 := -(5 * p - 6) / (5 * (2 * p - 1) * B2)
    let v3_6 := B1 / (5 * (2 * p - 1) * B2)
    let v3_7 := -(5 * p - 6) / (5 * (2 * p - 1) * B2)
    let u2_1 := (5 * p - 6) / B1
    let u2_2 := 1 / B1
    let u2_3 := 1 / (5 * (2 * p - 1) * B1)
    have hu1 : u2_1 + b1 = 0 := by dsimp [u2_1, b1]; ring
    have hu2 : u2_2 + b1 * u2_1 - c2 = 0 := by
      dsimp [u2_2, u2_1, b1, c2]; field_simp [hB1']; dsimp [B1, B2, F5_B1, F5_B2]; ring
    have hu3 : u2_3 + b1 * u2_2 - c2 * u3_1 = 0 := by
      dsimp [u2_3, u2_2, b1, c2, u3_1]; field_simp [hp2m1, hp2m1', hB1', hB2']
      dsimp [B1, B2, F5_B1, F5_B2]; ring
    have hu4 : b1 * u2_3 - c2 * u3_2 = 0 := by
      dsimp [u2_3, b1, c2, u3_2]; field_simp [hp2m1, hp2m1', hB1', hB2']; ring
    have hv8 : u2_3 - c2 * v3_6 = 0 := by
      dsimp [u2_3, c2, v3_6]; field_simp [hp2m1, hp2m1', hB1', hB2']; ring
    have hv9 : b1 * u2_3 - c2 * v3_7 = 0 := by
      dsimp [u2_3, b1, c2, v3_7]; field_simp [hp2m1, hp2m1', hB1', hB2']; ring
    change (1 + PowerSeries.C b1 * PowerSeries.X) *
        (1 + PowerSeries.C u2_1 * PowerSeries.X + PowerSeries.C u2_2 * PowerSeries.X ^ 2 +
          PowerSeries.C u2_3 * PowerSeries.X ^ 3 + PowerSeries.C u2_3 * PowerSeries.X ^ 8 * F₀) -
      PowerSeries.X ^ 2 * (PowerSeries.C c2 *
        (1 + PowerSeries.C u3_1 * PowerSeries.X + PowerSeries.C u3_2 * PowerSeries.X ^ 2 +
          (PowerSeries.C v3_6 * PowerSeries.X ^ 6 + PowerSeries.C v3_7 * PowerSeries.X ^ 7) * F₀)) =
      1
    calc
      (1 + PowerSeries.C b1 * PowerSeries.X) *
          (1 + PowerSeries.C u2_1 * PowerSeries.X + PowerSeries.C u2_2 * PowerSeries.X ^ 2 +
            PowerSeries.C u2_3 * PowerSeries.X ^ 3 +
            PowerSeries.C u2_3 * PowerSeries.X ^ 8 * F₀) -
        PowerSeries.X ^ 2 * (PowerSeries.C c2 *
          (1 + PowerSeries.C u3_1 * PowerSeries.X + PowerSeries.C u3_2 * PowerSeries.X ^ 2 +
            (PowerSeries.C v3_6 * PowerSeries.X ^ 6 +
              PowerSeries.C v3_7 * PowerSeries.X ^ 7) * F₀))
        = 1 + (PowerSeries.C u2_1 + PowerSeries.C b1) * PowerSeries.X +
            (PowerSeries.C u2_2 + PowerSeries.C b1 * PowerSeries.C u2_1 -
              PowerSeries.C c2) * PowerSeries.X ^ 2 +
            (PowerSeries.C u2_3 + PowerSeries.C b1 * PowerSeries.C u2_2 -
              PowerSeries.C c2 * PowerSeries.C u3_1) * PowerSeries.X ^ 3 +
            (PowerSeries.C b1 * PowerSeries.C u2_3 -
              PowerSeries.C c2 * PowerSeries.C u3_2) * PowerSeries.X ^ 4 +
            ((PowerSeries.C u2_3 - PowerSeries.C c2 * PowerSeries.C v3_6) * PowerSeries.X ^ 8 +
              (PowerSeries.C b1 * PowerSeries.C u2_3 -
                PowerSeries.C c2 * PowerSeries.C v3_7) * PowerSeries.X ^ 9) * F₀ := by ring
      _ = 1 := by
          simp only [hC, hCadd, hCsub, hu1, hu2, hu3, hu4, hv8, hv9, map_zero, zero_mul, add_zero]
  have h1 : F5_step1 p * 1 = PowerSeries.C c1 * D2 := by
    have hraw := tauPrev_mul_denom 0 c1 (uL := 1 + PowerSeries.C b1 * PowerSeries.X)
      (G := F5_step2 p) (D_next := D2) (N_next := PowerSeries.C c2 * D3) (by simp) h2
    change F5_step1 p * ((1 + PowerSeries.C b1 * PowerSeries.X) * D2 -
      PowerSeries.X ^ (0 + 2) * (PowerSeries.C c2 * D3)) =
      PowerSeries.C c1 * PowerSeries.X ^ 0 * D2 at hraw
    simpa [hD1] using hraw
  rw [mul_one] at h1
  rw [h1]
  have hq1 : c1 * ((5 * p - 6) / B1) = 5 * (2 * p - 1) * (5 * p - 6) := by
    dsimp [c1]; field_simp [hB1']
  have hq2 : c1 * (1 / B1) = 5 * (2 * p - 1) := by
    dsimp [c1]; field_simp [hB1']
  have hq3 : c1 * (1 / (5 * (2 * p - 1) * B1)) = 1 := by
    dsimp [c1]; field_simp [hp2m1, hB1']
  dsimp [D2, sec2_F5_F1, F₀]
  calc
    PowerSeries.C c1 *
        (1 + PowerSeries.C ((5 * p - 6) / B1) * PowerSeries.X +
          PowerSeries.C (1 / B1) * PowerSeries.X ^ 2 +
          PowerSeries.C (1 / (5 * (2 * p - 1) * B1)) * PowerSeries.X ^ 3 +
          PowerSeries.C (1 / (5 * (2 * p - 1) * B1)) * PowerSeries.X ^ 8 * motzkinPowSeries ℚ 5)
      = PowerSeries.C c1 +
          (PowerSeries.C c1 * PowerSeries.C ((5 * p - 6) / B1)) * PowerSeries.X +
          (PowerSeries.C c1 * PowerSeries.C (1 / B1)) * PowerSeries.X ^ 2 +
          (PowerSeries.C c1 * PowerSeries.C (1 / (5 * (2 * p - 1) * B1))) * PowerSeries.X ^ 3 +
          (PowerSeries.C c1 * PowerSeries.C (1 / (5 * (2 * p - 1) * B1))) *
            PowerSeries.X ^ 8 * motzkinPowSeries ℚ 5 := by ring
    _ = PowerSeries.C (5 * (2 * p - 1) * F5_B1 p) +
          PowerSeries.C (5 * (2 * p - 1) * (5 * p - 6)) * PowerSeries.X +
          PowerSeries.C (5 * (2 * p - 1)) * PowerSeries.X ^ 2 +
          PowerSeries.X ^ 3 + PowerSeries.X ^ 8 * motzkinPowSeries ℚ 5 := by
        simp only [hC, hq1, hq2, hq3, map_one, one_mul, c1, B1]

/-! ### The $15$-step shift recursion and initial values for $r = 5$ -/

private lemma sec2_F5_segA_hankel {p : ℚ} (k : ℕ) (hp : p = (k : ℚ) + 1) (m : ℕ) :
    hankelDet (m + 5) (sec2_F5_F1 p) = hankelDet m (sec2_F5_F6 p) := by
  obtain ⟨_, hp2m1, hB1, hB2, hB3, _, _, _, _⟩ := F5_B_ne_zero k hp
  rw [← F5_step1_eq k hp, F5_step1, hankelDet_tauPrev_d0,
    F5_step2, hankelDet_tauPrev_d0, F5_step3, hankelDet_tauPrev_d0,
    F5_step4, hankelDet_tauPrev_d0, F5_step5, hankelDet_tauPrev_d0]
  let B1 := F5_B1 p
  let B2 := F5_B2 p
  let B3 := F5_B3 p
  have hB1' : B1 ≠ 0 := hB1
  have hB2' : B2 ≠ 0 := hB2
  have hB3' : B3 ≠ 0 := hB3
  let c1 := 5 * (2 * p - 1) * B1
  let c2 := B2 / B1 ^ 2
  let c3 := -B1 * B3 / (25 * (2 * p - 1) ^ 2 * B2 ^ 2)
  let c4 := B2 / B3 ^ 2
  let c5 := -5 * (2 * p - 1) * B3
  have hp1 : c1 * c2 * c3 * c4 * c5 = 1 := by
    dsimp [c1, c2, c3, c4, c5]; field_simp [hp2m1, hB1', hB2', hB3']; ring
  have hp5 : c1 ^ 5 * c2 ^ 4 * c3 ^ 3 * c4 ^ 2 * c5 = 1 := by
    dsimp [c1, c2, c3, c4, c5]; field_simp [hp2m1, hB1', hB2', hB3']; ring
  have hpow : c1 ^ (m + 4 + 1) *
      (c2 ^ (m + 3 + 1) * (c3 ^ (m + 2 + 1) * (c4 ^ (m + 1 + 1) * c5 ^ (m + 1)))) = 1 := by
    calc
      c1 ^ (m + 4 + 1) *
          (c2 ^ (m + 3 + 1) * (c3 ^ (m + 2 + 1) * (c4 ^ (m + 1 + 1) * c5 ^ (m + 1))))
        = (c1 * c2 * c3 * c4 * c5) ^ m * (c1 ^ 5 * c2 ^ 4 * c3 ^ 3 * c4 ^ 2 * c5) := by
            simp only [pow_add, pow_one, mul_pow]; ring
      _ = 1 ^ m * 1 := by rw [hp1, hp5]
      _ = 1 := by rw [one_pow, one_mul]
  change c1 ^ (m + 4 + 1) * (c2 ^ (m + 3 + 1) * (c3 ^ (m + 2 + 1) *
    (c4 ^ (m + 1 + 1) * (c5 ^ (m + 1) * hankelDet m (sec2_F5_F6 p))))) =
    hankelDet m (sec2_F5_F6 p)
  linear_combination hankelDet m (sec2_F5_F6 p) * hpow

private lemma sec2_F5_segB_hankel {p : ℚ} (k : ℕ) (hp : p = (k : ℚ) + 1) (m : ℕ) :
    hankelDet (m + 6) (sec2_F5_F6 p) = 1000 * p ^ 3 * hankelDet m (sec2_F5_F10 p) := by
  obtain ⟨hp0, _, _, _, _, hB4, hB5, _, _⟩ := F5_B_ne_zero k hp
  rw [← F5_step6_eq k hp, F5_step6, hankelDet_tauPrev_d0,
    F5_step7, hankelDet_tauPrev_d0, F5_step8, hankelDet_tauPrev_d0,
    F5_step9, F5_uL9, hankelDet_tauPrev_d2]
  let B4 := F5_B4 p
  let B5 := F5_B5 p
  have hB4' : B4 ≠ 0 := hB4
  have hB5' : B5 ≠ 0 := hB5
  let c6 := 5 * p * B4
  let c7 := B5 / B4 ^ 2
  let c8 := -8 * B4 / B5 ^ 2
  let c9 := -B5 / (40 * p)
  have hprod : c6 * c7 * c8 * c9 = 1 := by
    dsimp [c6, c7, c8, c9]; field_simp [hp0, hB4', hB5']; ring
  have hconst : c6 ^ 6 * c7 ^ 5 * c8 ^ 4 * (-c9 ^ 3) = 1000 * p ^ 3 := by
    dsimp [c6, c7, c8, c9]; field_simp [hp0, hB4', hB5']; ring
  have hpow : c6 ^ (m + 5 + 1) * (c7 ^ (m + 4 + 1) * (c8 ^ (m + 3 + 1) * (-c9 ^ (m + 3)))) =
      1000 * p ^ 3 := by
    calc
      c6 ^ (m + 5 + 1) * (c7 ^ (m + 4 + 1) * (c8 ^ (m + 3 + 1) * (-c9 ^ (m + 3))))
        = (c6 * c7 * c8 * c9) ^ m * (c6 ^ 6 * c7 ^ 5 * c8 ^ 4 * (-c9 ^ 3)) := by
            simp only [pow_add, pow_one, mul_pow]; ring
      _ = 1 ^ m * (1000 * p ^ 3) := by rw [hprod, hconst]
      _ = 1000 * p ^ 3 := by rw [one_pow, one_mul]
  change c6 ^ (m + 5 + 1) * (c7 ^ (m + 4 + 1) * (c8 ^ (m + 3 + 1) *
    (-c9 ^ (m + 3) * hankelDet m (sec2_F5_F10 p)))) =
    1000 * p ^ 3 * hankelDet m (sec2_F5_F10 p)
  linear_combination hankelDet m (sec2_F5_F10 p) * hpow

private lemma sec2_F5_segC_hankel {p : ℚ} (k : ℕ) (hp : p = (k : ℚ) + 1) (m : ℕ) :
    hankelDet (m + 4) (sec2_F5_F10 p) =
      (1 / (1000 * p ^ 3)) * hankelDet m (sec2_F5_F1 (p + 1)) := by
  obtain ⟨hp0, _, _, _, _, _, _, hB6, hB7⟩ := F5_B_ne_zero k hp
  rw [← F5_step10_eq k hp, F5_step10, hankelDet_tauPrev_d0,
    F5_step11, hankelDet_tauPrev_d0, F5_step12, hankelDet_tauPrev_d0,
    F5_step13, hankelDet_tauPrev_d0]
  let B6 := F5_B6 p
  let B7 := F5_B7 p
  have hB6' : B6 ≠ 0 := hB6
  have hB7' : B7 ≠ 0 := hB7
  let c10 := B6 / (40 * p)
  let c11 := -8 * B7 / B6 ^ 2
  let c12 := B6 / B7 ^ 2
  let c13 := -5 * p * B7
  have hprod : c10 * c11 * c12 * c13 = 1 := by
    dsimp [c10, c11, c12, c13]; field_simp [hp0, hB6', hB7']; ring
  have hconst : c10 ^ 4 * c11 ^ 3 * c12 ^ 2 * c13 = 1 / (1000 * p ^ 3) := by
    dsimp [c10, c11, c12, c13]; field_simp [hp0, hB6', hB7']; ring
  have hpow : c10 ^ (m + 3 + 1) * (c11 ^ (m + 2 + 1) * (c12 ^ (m + 1 + 1) * c13 ^ (m + 1))) =
      1 / (1000 * p ^ 3) := by
    calc
      c10 ^ (m + 3 + 1) * (c11 ^ (m + 2 + 1) * (c12 ^ (m + 1 + 1) * c13 ^ (m + 1)))
        = (c10 * c11 * c12 * c13) ^ m * (c10 ^ 4 * c11 ^ 3 * c12 ^ 2 * c13) := by
            simp only [pow_add, pow_one, mul_pow]; ring
      _ = 1 ^ m * (1 / (1000 * p ^ 3)) := by rw [hprod, hconst]
      _ = 1 / (1000 * p ^ 3) := by rw [one_pow, one_mul]
  change c10 ^ (m + 3 + 1) * (c11 ^ (m + 2 + 1) * (c12 ^ (m + 1 + 1) *
    (c13 ^ (m + 1) * hankelDet m (sec2_F5_F1 (p + 1))))) =
    (1 / (1000 * p ^ 3)) * hankelDet m (sec2_F5_F1 (p + 1))
  linear_combination hankelDet m (sec2_F5_F1 (p + 1)) * hpow

/-- The $15$-step shift recursion for $r = 5$:
$H_{m+15}(F_1^{(p)}) = H_m(F_1^{(p+1)})$ for every $p = k + 1$. -/
theorem sec2_F5_recursion (k m : ℕ) :
    hankelDet (m + 15) (sec2_F5_F1 ((k : ℚ) + 1)) =
      hankelDet m (sec2_F5_F1 ((k : ℚ) + 2)) := by
  have hp0 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hA := sec2_F5_segA_hankel k rfl (m + 10)
  have hB := sec2_F5_segB_hankel k rfl (m + 4)
  have hC := sec2_F5_segC_hankel k rfl m
  have h15 : m + 15 = m + 10 + 5 := by omega
  have h10 : m + 10 = m + 4 + 6 := by omega
  rw [h15, hA, h10, hB, hC]
  have hp2 : ((k : ℚ) + 1 + 1) = (k : ℚ) + 2 := by ring
  rw [hp2]
  field_simp [hp0]

/-- Iterated shift for $r = 5$: $H_{15n + j + 1}(F(x, 5)) = H_j(F_1^{(n+1)})$. -/
theorem sec2_F5_shift (n j : ℕ) :
    hankelDet (15 * n + j + 1) (motzkinPowSeries ℚ 5) =
      hankelDet j (sec2_F5_F1 ((n : ℚ) + 1)) := by
  rw [sec2_F5_eq_G0]
  suffices h : ∀ t k m : ℕ,
      hankelDet (15 * t + m) (sec2_F5_F1 ((k : ℚ) + 1)) =
        hankelDet m (sec2_F5_F1 (((k + t : ℕ) : ℚ) + 1)) by
    simpa [Nat.zero_add] using h n 0 j
  intro t
  induction t with
  | zero => intro k m; simp
  | succ t ih =>
    intro k m
    have hidx : 15 * (t + 1) + m = (15 * t + m) + 15 := by omega
    rw [hidx, sec2_F5_recursion]
    have hcast : ((k : ℚ) + 2) = (((k + 1 : ℕ) : ℚ) + 1) := by push_cast; ring
    rw [hcast, ih (k + 1) m]
    have hkt : k + 1 + t = k + (t + 1) := by omega
    rw [hkt]

/-- Initial values $H_0(F_1^{(n+1)}), \dots, H_{15}(F_1^{(n+1)})$ for $r = 5$. -/
theorem sec2_F5_initial_values (n : ℕ) :
    let q : ℚ := (n : ℚ)
    let F := sec2_F5_F1 (q + 1)
    hankelDet 0 F = 1 ∧
    hankelDet 1 F = 5 * (2 * q + 1) * (50 * q ^ 2 + 15 * q - 1) ∧
    hankelDet 2 F = 25 * (25 * q ^ 2 + 25 * q - 2) * (2 * q + 1) ^ 2 ∧
    hankelDet 3 F = -5 * (50 * q ^ 2 + 85 * q + 34) * (2 * q + 1) ∧
    hankelDet 4 F = 1 ∧
    hankelDet 5 F = 1 ∧
    hankelDet 6 F = 5 * (q + 1) * (100 * q ^ 2 + 120 * q + 33) ∧
    hankelDet 7 F = 25 * (q + 1) ^ 2 * (100 * q ^ 2 + 100 * q + 17) ∧
    hankelDet 8 F = -1000 * (q + 1) ^ 3 ∧
    hankelDet 9 F = 0 ∧
    hankelDet 10 F = 0 ∧
    hankelDet 11 F = 1000 * (q + 1) ^ 3 ∧
    hankelDet 12 F = 25 * (q + 1) ^ 2 * (100 * q ^ 2 + 300 * q + 217) ∧
    hankelDet 13 F = -5 * (q + 1) * (100 * q ^ 2 + 280 * q + 193) ∧
    hankelDet 14 F = 1 ∧
    hankelDet 15 F = 1 := by
  dsimp only
  set p : ℚ := (n : ℚ) + 1
  have hp : p = (n : ℚ) + 1 := rfl
  obtain ⟨hp0, hp2m1, hB1, hB2, hB3, hB4, hB5, hB6, hB7⟩ := F5_B_ne_zero n hp
  have hA1 : ∀ m, hankelDet (m + 1) (sec2_F5_F1 p) =
      (5 * (2 * p - 1) * F5_B1 p) ^ (m + 1) * hankelDet m (F5_step2 p) := by
    intro m; rw [← F5_step1_eq n hp, F5_step1, hankelDet_tauPrev_d0]
  have hA2 : ∀ m, hankelDet (m + 1) (F5_step2 p) =
      (F5_B2 p / F5_B1 p ^ 2) ^ (m + 1) * hankelDet m (F5_step3 p) := by
    intro m; rw [F5_step2, hankelDet_tauPrev_d0]
  have hA3 : ∀ m, hankelDet (m + 1) (F5_step3 p) =
      (-F5_B1 p * F5_B3 p / (25 * (2 * p - 1) ^ 2 * F5_B2 p ^ 2)) ^ (m + 1) *
        hankelDet m (F5_step4 p) := by
    intro m; rw [F5_step3, hankelDet_tauPrev_d0]
  have hA4 : ∀ m, hankelDet (m + 1) (F5_step4 p) =
      (F5_B2 p / F5_B3 p ^ 2) ^ (m + 1) * hankelDet m (F5_step5 p) := by
    intro m; rw [F5_step4, hankelDet_tauPrev_d0]
  have hB1s : ∀ m, hankelDet (m + 1) (sec2_F5_F6 p) =
      (5 * p * F5_B4 p) ^ (m + 1) * hankelDet m (F5_step7 p) := by
    intro m; rw [← F5_step6_eq n hp, F5_step6, hankelDet_tauPrev_d0]
  have hB2s : ∀ m, hankelDet (m + 1) (F5_step7 p) =
      (F5_B5 p / F5_B4 p ^ 2) ^ (m + 1) * hankelDet m (F5_step8 p) := by
    intro m; rw [F5_step7, hankelDet_tauPrev_d0]
  have hB3s : ∀ m, hankelDet (m + 1) (F5_step8 p) =
      (-8 * F5_B4 p / F5_B5 p ^ 2) ^ (m + 1) * hankelDet m (F5_step9 p) := by
    intro m; rw [F5_step8, hankelDet_tauPrev_d0]
  have hC1 : ∀ m, hankelDet (m + 1) (sec2_F5_F10 p) =
      (F5_B6 p / (40 * p)) ^ (m + 1) * hankelDet m (F5_step11 p) := by
    intro m; rw [← F5_step10_eq n hp, F5_step10, hankelDet_tauPrev_d0]
  have hC2 : ∀ m, hankelDet (m + 1) (F5_step11 p) =
      (-8 * F5_B7 p / F5_B6 p ^ 2) ^ (m + 1) * hankelDet m (F5_step12 p) := by
    intro m; rw [F5_step11, hankelDet_tauPrev_d0]
  have hC3 : ∀ m, hankelDet (m + 1) (F5_step12 p) =
      (F5_B6 p / F5_B7 p ^ 2) ^ (m + 1) * hankelDet m (F5_step13 p) := by
    intro m; rw [F5_step12, hankelDet_tauPrev_d0]
  refine ⟨hankelDet_zero _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA1 0, hankelDet_zero, pow_one, mul_one, hp]; dsimp [F5_B1]; ring
  · rw [hA1 1, hA2 0, hankelDet_zero, mul_one]
    simp only [Nat.reduceAdd, pow_one]; field_simp [hB1]; rw [hp]; dsimp [F5_B2]; ring
  · rw [hA1 2, hA2 1, hA3 0, hankelDet_zero, mul_one]
    simp only [Nat.reduceAdd, pow_one]; field_simp [hp2m1, hB1, hB2]; rw [hp]; dsimp [F5_B3]; ring
  · rw [hA1 3, hA2 2, hA3 1, hA4 0, hankelDet_zero, mul_one]
    simp only [Nat.reduceAdd, pow_one]; field_simp [hp2m1, hB1, hB2, hB3]; ring
  · have h := sec2_F5_segA_hankel n hp 0
    rw [zero_add, hankelDet_zero] at h; exact h
  · have h := sec2_F5_segA_hankel n hp 1
    rw [show 1 + 5 = 6 from rfl] at h
    rw [h, hB1s 0, hankelDet_zero, pow_one, mul_one, hp]; dsimp [F5_B4]; ring
  · have h := sec2_F5_segA_hankel n hp 2
    rw [show 2 + 5 = 7 from rfl] at h
    rw [h, hB1s 1, hB2s 0, hankelDet_zero, mul_one]
    simp only [Nat.reduceAdd, pow_one]; field_simp [hB4]; rw [hp]; dsimp [F5_B5]; ring
  · have h := sec2_F5_segA_hankel n hp 3
    rw [show 3 + 5 = 8 from rfl] at h
    rw [h, hB1s 2, hB2s 1, hB3s 0, hankelDet_zero, mul_one]
    simp only [Nat.reduceAdd, pow_one]; field_simp [hB4, hB5]; ring
  · have h := sec2_F5_segA_hankel n hp 4
    rw [show 4 + 5 = 9 from rfl] at h
    rw [h, hB1s 3, hB2s 2, hB3s 1, F5_step9, hankelDet_tauPrev_d2_eq_zero (by omega) (by omega)]
    simp
  · have h := sec2_F5_segA_hankel n hp 5
    rw [show 5 + 5 = 10 from rfl] at h
    rw [h, hB1s 4, hB2s 3, hB3s 2, F5_step9, hankelDet_tauPrev_d2_eq_zero (by omega) (by omega)]
    simp
  · have hA := sec2_F5_segA_hankel n hp 6
    have hB := sec2_F5_segB_hankel n hp 0
    rw [show 6 + 5 = 11 from rfl] at hA
    rw [zero_add, hankelDet_zero, mul_one] at hB
    rw [hA, hB, hp]
  · have hA := sec2_F5_segA_hankel n hp 7
    have hB := sec2_F5_segB_hankel n hp 1
    rw [show 7 + 5 = 12 from rfl] at hA
    rw [show 1 + 6 = 7 from rfl] at hB
    rw [hA, hB, hC1 0, hankelDet_zero, pow_one, mul_one]
    field_simp [hp0]; rw [hp]; dsimp [F5_B6]; ring
  · have hA := sec2_F5_segA_hankel n hp 8
    have hB := sec2_F5_segB_hankel n hp 2
    rw [show 8 + 5 = 13 from rfl] at hA
    rw [show 2 + 6 = 8 from rfl] at hB
    rw [hA, hB, hC1 1, hC2 0, hankelDet_zero, mul_one]
    simp only [Nat.reduceAdd, pow_one]; field_simp [hp0, hB6]; rw [hp]; dsimp [F5_B7]; ring
  · have hA := sec2_F5_segA_hankel n hp 9
    have hB := sec2_F5_segB_hankel n hp 3
    rw [show 9 + 5 = 14 from rfl] at hA
    rw [show 3 + 6 = 9 from rfl] at hB
    rw [hA, hB, hC1 2, hC2 1, hC3 0, hankelDet_zero, mul_one]
    simp only [Nat.reduceAdd, pow_one]; field_simp [hp0, hB6, hB7]; ring
  · have h := sec2_F5_recursion n 0
    rw [zero_add, hankelDet_zero] at h; exact h

/-! ### Theorem 5 (`\label{example-F5}`, repaired line 251 sign) -/

/-- Theorem 5 (`\label{example-F5}`, `main.tex:242-256`) over $\mathbb{Q}$, with the sharp
repaired sign $H_{15n+9}(F(x, 5)) = -1000(n+1)^3$ and $H_{15n+12}(F(x, 5)) = +1000(n+1)^3$. -/
theorem theorem5_rat (n : ℕ) :
    let q : ℚ := (n : ℚ)
    let F := motzkinPowSeries ℚ 5
    hankelDet (15 * n) F = 1 ∧
    hankelDet (15 * n + 1) F = 1 ∧
    hankelDet (15 * n + 2) F = 5 * (2 * q + 1) * (50 * q ^ 2 + 15 * q - 1) ∧
    hankelDet (15 * n + 3) F = 25 * (25 * q ^ 2 + 25 * q - 2) * (2 * q + 1) ^ 2 ∧
    hankelDet (15 * n + 4) F = -5 * (50 * q ^ 2 + 85 * q + 34) * (2 * q + 1) ∧
    hankelDet (15 * n + 5) F = 1 ∧
    hankelDet (15 * n + 6) F = 1 ∧
    hankelDet (15 * n + 7) F = 5 * (q + 1) * (100 * q ^ 2 + 120 * q + 33) ∧
    hankelDet (15 * n + 8) F = 25 * (q + 1) ^ 2 * (100 * q ^ 2 + 100 * q + 17) ∧
    hankelDet (15 * n + 9) F = -1000 * (q + 1) ^ 3 ∧
    hankelDet (15 * n + 10) F = 0 ∧
    hankelDet (15 * n + 11) F = 0 ∧
    hankelDet (15 * n + 12) F = 1000 * (q + 1) ^ 3 ∧
    hankelDet (15 * n + 13) F = 25 * (q + 1) ^ 2 * (100 * q ^ 2 + 300 * q + 217) ∧
    hankelDet (15 * n + 14) F = -5 * (q + 1) * (100 * q ^ 2 + 280 * q + 193) := by
  dsimp only
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _⟩ :=
    sec2_F5_initial_values n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases n with
    | zero => simp [hankelDet_zero]
    | succ m =>
      have hidx : 15 * (m + 1) = 15 * m + 14 + 1 := by omega
      rw [hidx, sec2_F5_shift m 14]
      exact (sec2_F5_initial_values m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [show 15 * n + 1 = 15 * n + 0 + 1 by omega, sec2_F5_shift n 0]; exact h0
  · rw [show 15 * n + 2 = 15 * n + 1 + 1 by omega, sec2_F5_shift n 1]; exact h1
  · rw [show 15 * n + 3 = 15 * n + 2 + 1 by omega, sec2_F5_shift n 2]; exact h2
  · rw [show 15 * n + 4 = 15 * n + 3 + 1 by omega, sec2_F5_shift n 3]; exact h3
  · rw [show 15 * n + 5 = 15 * n + 4 + 1 by omega, sec2_F5_shift n 4]; exact h4
  · rw [show 15 * n + 6 = 15 * n + 5 + 1 by omega, sec2_F5_shift n 5]; exact h5
  · rw [show 15 * n + 7 = 15 * n + 6 + 1 by omega, sec2_F5_shift n 6]; exact h6
  · rw [show 15 * n + 8 = 15 * n + 7 + 1 by omega, sec2_F5_shift n 7]; exact h7
  · rw [show 15 * n + 9 = 15 * n + 8 + 1 by omega, sec2_F5_shift n 8]; exact h8
  · rw [show 15 * n + 10 = 15 * n + 9 + 1 by omega, sec2_F5_shift n 9]; exact h9
  · rw [show 15 * n + 11 = 15 * n + 10 + 1 by omega, sec2_F5_shift n 10]; exact h10
  · rw [show 15 * n + 12 = 15 * n + 11 + 1 by omega, sec2_F5_shift n 11]; exact h11
  · rw [show 15 * n + 13 = 15 * n + 12 + 1 by omega, sec2_F5_shift n 12]; exact h12
  · rw [show 15 * n + 14 = 15 * n + 13 + 1 by omega, sec2_F5_shift n 13]; exact h13

private lemma cast_int_eq_of_rat_5 {a b : ℤ} (h : (a : ℚ) = (b : ℚ)) : a = b := by
  exact_mod_cast h

/-- **Theorem 5** (`\label{example-F5}`, `main.tex:242-256`, repaired sign at line 251) over any
commutative ring $R$: for every $n \in \mathbb{N}$, all fifteen residue classes of
$H_{15n+j}(F(x, 5))$ are given by closed-form polynomials in $n$, with
$H_{15n+9}(F(x, 5)) = -1000(n+1)^3$ and $H_{15n+12}(F(x, 5)) = +1000(n+1)^3$. -/
theorem theorem5 (R : Type*) [CommRing R] (n : ℕ) :
    let z : ℤ := (n : ℤ)
    let F := motzkinPowSeries R 5
    hankelDet (15 * n) F = 1 ∧
    hankelDet (15 * n + 1) F = 1 ∧
    hankelDet (15 * n + 2) F = (5 * (2 * z + 1) * (50 * z ^ 2 + 15 * z - 1) : ℤ) ∧
    hankelDet (15 * n + 3) F = (25 * (25 * z ^ 2 + 25 * z - 2) * (2 * z + 1) ^ 2 : ℤ) ∧
    hankelDet (15 * n + 4) F = (-5 * (50 * z ^ 2 + 85 * z + 34) * (2 * z + 1) : ℤ) ∧
    hankelDet (15 * n + 5) F = 1 ∧
    hankelDet (15 * n + 6) F = 1 ∧
    hankelDet (15 * n + 7) F = (5 * (z + 1) * (100 * z ^ 2 + 120 * z + 33) : ℤ) ∧
    hankelDet (15 * n + 8) F = (25 * (z + 1) ^ 2 * (100 * z ^ 2 + 100 * z + 17) : ℤ) ∧
    hankelDet (15 * n + 9) F = (-1000 * (z + 1) ^ 3 : ℤ) ∧
    hankelDet (15 * n + 10) F = 0 ∧
    hankelDet (15 * n + 11) F = 0 ∧
    hankelDet (15 * n + 12) F = (1000 * (z + 1) ^ 3 : ℤ) ∧
    hankelDet (15 * n + 13) F = (25 * (z + 1) ^ 2 * (100 * z ^ 2 + 300 * z + 217) : ℤ) ∧
    hankelDet (15 * n + 14) F = (-5 * (z + 1) * (100 * z ^ 2 + 280 * z + 193) : ℤ) := by
  dsimp only
  have hmap : ∀ m : ℕ, hankelDet m (motzkinPowSeries R 5) =
      ((hankelDet m (motzkinPowSeries ℤ 5) : ℤ) : R) := by
    intro m
    simpa [Int.castRingHom] using (map_hankelDet_motzkinPowSeries (Int.castRingHom R) 5 m).symm
  have hQ : ∀ m : ℕ, ((hankelDet m (motzkinPowSeries ℤ 5) : ℤ) : ℚ) =
      hankelDet m (motzkinPowSeries ℚ 5) := by
    intro m
    simpa [Int.castRingHom] using map_hankelDet_motzkinPowSeries (Int.castRingHom ℚ) 5 m
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := theorem5_rat n
  have hz : ∀ (m : ℕ) (v : ℤ), hankelDet m (motzkinPowSeries ℚ 5) = (v : ℚ) →
      hankelDet m (motzkinPowSeries R 5) = (v : R) := by
    intro m v hv
    rw [hmap m]
    have hEq : hankelDet m (motzkinPowSeries ℤ 5) = v := cast_int_eq_of_rat_5 (by rw [hQ m, hv])
    rw [hEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hz (15 * n) 1 (by simpa using h0)
  · simpa using hz (15 * n + 1) 1 (by simpa using h1)
  · exact hz (15 * n + 2) _ (by push_cast; exact h2)
  · exact hz (15 * n + 3) _ (by push_cast; exact h3)
  · exact hz (15 * n + 4) _ (by push_cast; exact h4)
  · simpa using hz (15 * n + 5) 1 (by simpa using h5)
  · simpa using hz (15 * n + 6) 1 (by simpa using h6)
  · exact hz (15 * n + 7) _ (by push_cast; exact h7)
  · exact hz (15 * n + 8) _ (by push_cast; exact h8)
  · exact hz (15 * n + 9) _ (by push_cast; exact h9)
  · simpa using hz (15 * n + 10) 0 (by simpa using h10)
  · simpa using hz (15 * n + 11) 0 (by simpa using h11)
  · exact hz (15 * n + 12) _ (by push_cast; exact h12)
  · exact hz (15 * n + 13) _ (by push_cast; exact h13)
  · exact hz (15 * n + 14) _ (by push_cast; exact h14)

/-- Disproof of the literal compiled line-251 statement of Theorem 5 (`main.tex:251`,
`arXiv:2502.21050v1`), which claims $H_{15n+9}(F(x, 5)) = 1000(n+1)^3$: at $n = 0$,
$H_9(F(x, 5)) = -1000 \neq 1000$. -/
theorem not_theorem5_literal_compiled :
    ¬ (∀ n : ℕ,
      hankelDet (15 * n + 9) (motzkinPowSeries ℤ 5) = 1000 * ((n : ℤ) + 1) ^ 3) := by
  intro h
  have h0 := h 0
  have htrue : hankelDet 9 (motzkinPowSeries ℤ 5) = -1000 := by
    have ht := (theorem5 ℤ 0).2.2.2.2.2.2.2.2.2.1
    simpa using ht
  norm_num at h0
  omega

end

end Papers.arxiv_2502_21050
