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

/-!
# Hankel Determinants for $r = 1, 2, 3$: Theorem 1 (`\label{example-F3}`) and Section 3.1

This module formalizes the Hankel determinant evaluations for the $r = 1, 2, 3$ convolution powers
of the Motzkin generating function $F(x, r) = M(x)^r$ from Section 1 (`main.tex:171-191`) and
Section 3.1 (`main.tex:383-422`) of Ying Wang and Yingrui Zhang, *"Hankel determinants for
convolution powers of Motzkin numbers"* (`arXiv:2502.21050v1`):

* $H_n(F(x, 1)) = H_n(M(x)) = 1$ for all $n \in \mathbb{N}$ (`main.tex:173`), proved as a
  $1$-step fixed point $\tau(M) = M$ of Sulanke–Xin's transformation $\tau$.
* **Theorem 1, Part 1** (`\label{example-F3}`, `main.tex:179-185`):
  $$H_n(F(x, 2)) = \begin{cases}
    1, & n \bmod 12 \in \{0, 1, 2, 3\}, \\
    0, & n \bmod 12 \in \{4, 5, 10, 11\}, \\
    -1, & n \bmod 12 \in \{6, 7, 8, 9\},
  \end{cases}$$
  proved via the $4$-step periodic $\tau$-orbit $F_0 \to F_1 \to F_2 \to F_3 \to F_0$ with
  $d_3 = 2$, yielding $H_{n+6}(F(x, 2)) = -H_n(F(x, 2))$.
* **Theorem 1, Part 2** (`\label{example-F3}`, `main.tex:189`) and **Section 3.1**
  (`main.tex:384-422`):
  $$H_{3n}(F(x, 3)) = H_{3n+1}(F(x, 3)) = (-1)^n (n + 1)^2, \qquad H_{3n+2}(F(x, 3)) = 0,$$
  proved via the shifted-periodic $\tau$-chain $F_0 \to F_1^{(1)}$ (`\eqref{e-3G0}`,
  `main.tex:396`) and $F_1^{(p)} \to F_2^{(p)} \to F_1^{(p+1)}$ (`main.tex:400-421`).

## Main declarations

* `Papers.«arxiv-2502.21050».hankelDet_motzkinPowSeries_one`
* `Papers.«arxiv-2502.21050».hankelDet_motzkinPowSeries_two_add_six`
* `Papers.«arxiv-2502.21050».theorem1_part1`
* `Papers.«arxiv-2502.21050».sec3_F3_F1_functional_eq`
* `Papers.«arxiv-2502.21050».sec3_eq_3G0`
* `Papers.«arxiv-2502.21050».sec3_F3_recursion`
* `Papers.«arxiv-2502.21050».sec3_eq_3G3n`
* `Papers.«arxiv-2502.21050».theorem1_part2`
-/

public section

noncomputable section

namespace Papers.arxiv_2502_21050

open Matrix PowerSeries

/-! ### 1. Case $r = 1$: $H_n(F(x, 1)) = H_n(M(x)) = 1$ (`main.tex:173`) -/

/-- One step of Sulanke–Xin's transformation $\tau$ shows $H_{m+1}(M(x)) = H_m(M(x))$ because
$M(x)(1 - x - x^2 M(x)) = 1$ is a fixed point of $\tau$ with $d = 0$ and $u_L(x) = 1 - x$. -/
theorem hankelDet_motzkinPowSeries_one_succ (R : Type*) [CommRing R] (m : ℕ) :
    hankelDet (m + 1) (motzkinPowSeries R 1) = hankelDet m (motzkinPowSeries R 1) := by
  let M := PowerSeries.motzkinSeries R
  let uL : R⟦X⟧ := 1 + PowerSeries.C (-1 : R) * PowerSeries.X
  let B : R⟦X⟧ := uL - PowerSeries.X ^ (0 + 2) * M
  have hBM : B * M = 1 := by
    dsimp [B, uL, M]
    have h := motzkinSeries_mul_one_sub_X_sub_X_sq R
    simp only [map_neg, map_one]
    linear_combination h
  have hB0 : PowerSeries.constantCoeff B = 1 := by
    dsimp [B, uL]
    simp
  have hM0 : PowerSeries.constantCoeff M = 1 := PowerSeries.constantCoeff_motzkinSeries
  have hstep := hankelDet_tau_step m (1 : R) (F := M) (F₀ := M) (B := B) (uL := uL) (G := M)
    (by simp) hBM rfl hB0 hM0 (coeff_add_two_one_add_C_mul_X (-1 : R))
  have hm : 0 + 1 + m = m + 1 := by omega
  rw [hm] at hstep
  simpa [motzkinPowSeries_one, M] using hstep

/-- For every $n \in \mathbb{N}$, $H_n(F(x, 1)) = H_n(M(x)) = 1$ (`main.tex:173`). -/
theorem hankelDet_motzkinPowSeries_one (R : Type*) [CommRing R] :
    ∀ n : ℕ, hankelDet n (motzkinPowSeries R 1) = 1
  | 0 => hankelDet_zero _
  | m + 1 => by
    rw [hankelDet_motzkinPowSeries_one_succ R m, hankelDet_motzkinPowSeries_one R m]

/-- Simp normal-form version of `hankelDet_motzkinPowSeries_one`:
$H_n(M(x)) = 1$ for all $n \in \mathbb{N}$ (`main.tex:173`). -/
@[simp]
theorem hankelDet_motzkinSeries (R : Type*) [CommRing R] (n : ℕ) :
    hankelDet n (PowerSeries.motzkinSeries R) = 1 := by
  simpa [motzkinPowSeries_one] using hankelDet_motzkinPowSeries_one R n

/-! ### 2. Case $r = 2$: Theorem 1, Part 1 (`\label{example-F3}`, `main.tex:179-185`) -/

/-- The expected $12$-periodic value of $H_n(F(x, 2))$ from Theorem 1, Part 1
(`main.tex:179-185`): $1$ for $n \bmod 12 \in \{0, 1, 2, 3\}$,
$0$ for $n \bmod 12 \in \{4, 5, 10, 11\}$, and $-1$ for $n \bmod 12 \in \{6, 7, 8, 9\}$. -/
def hankelF2Value (R : Type*) [CommRing R] (n : ℕ) : R :=
  if n % 12 = 0 ∨ n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 3 then 1
  else if n % 12 = 4 ∨ n % 12 = 5 ∨ n % 12 = 10 ∨ n % 12 = 11 then 0
  else -1

/-- Definitional expansion of `hankelF2Value`. -/
theorem hankelF2Value_def (R : Type*) [CommRing R] (n : ℕ) :
    hankelF2Value R n =
      if n % 12 = 0 ∨ n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 3 then 1
      else if n % 12 = 4 ∨ n % 12 = 5 ∨ n % 12 = 10 ∨ n % 12 = 11 then 0
      else -1 := by
  rfl

private def F2_step3 (R : Type*) [CommRing R] : R⟦X⟧ :=
  tauPrev 2 (1 : R)
    (1 + PowerSeries.C (-2 : R) * PowerSeries.X + PowerSeries.C (-1 : R) * PowerSeries.X ^ 2 +
      PowerSeries.C (0 : R) * PowerSeries.X ^ 3)
    (motzkinPowSeries R 2)

private def F2_step2 (R : Type*) [CommRing R] : R⟦X⟧ :=
  tauPrev 0 (1 : R) (1 + PowerSeries.C (-2 : R) * PowerSeries.X) (F2_step3 R)

private def F2_step1 (R : Type*) [CommRing R] : R⟦X⟧ :=
  tauPrev 0 (1 : R) (1 + PowerSeries.C (0 : R) * PowerSeries.X) (F2_step2 R)

private def F2_step0 (R : Type*) [CommRing R] : R⟦X⟧ :=
  tauPrev 0 (1 : R) (1 + PowerSeries.C (-2 : R) * PowerSeries.X) (F2_step1 R)

private theorem F2_step0_eq (R : Type*) [CommRing R] :
    F2_step0 R = motzkinPowSeries R 2 := by
  let F₀ := motzkinPowSeries R 2
  have hF₀ : F₀ * (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2 - PowerSeries.X ^ 4 * F₀) = 1 :=
    motzkinPowSeries_functional_eq_two R
  let u3 : R⟦X⟧ :=
    1 + PowerSeries.C (-2 : R) * PowerSeries.X + PowerSeries.C (-1 : R) * PowerSeries.X ^ 2 +
      PowerSeries.C (0 : R) * PowerSeries.X ^ 3
  let u2 : R⟦X⟧ := 1 + PowerSeries.C (-2 : R) * PowerSeries.X
  let u1 : R⟦X⟧ := 1 + PowerSeries.C (0 : R) * PowerSeries.X
  let u0 : R⟦X⟧ := 1 + PowerSeries.C (-2 : R) * PowerSeries.X
  have h3 := tauPrev_mul_denom 2 (1 : R) (uL := u3) (G := F₀) (D_next := 1) (N_next := F₀)
    (by simp [u3]) (mul_one F₀)
  let D3 := u3 * 1 - PowerSeries.X ^ (2 + 2) * F₀
  let N3 := PowerSeries.C (1 : R) * PowerSeries.X ^ 2 * (1 : R⟦X⟧)
  have h2 := tauPrev_mul_denom 0 (1 : R) (uL := u2) (G := F2_step3 R) (D_next := D3)
    (N_next := N3) (by simp [u2]) h3
  let D2 := u2 * D3 - PowerSeries.X ^ (0 + 2) * N3
  let N2 := PowerSeries.C (1 : R) * PowerSeries.X ^ 0 * D3
  have h1 := tauPrev_mul_denom 0 (1 : R) (uL := u1) (G := F2_step2 R) (D_next := D2)
    (N_next := N2) (by simp [u1]) h2
  let D1 := u1 * D2 - PowerSeries.X ^ (0 + 2) * N2
  let N1 := PowerSeries.C (1 : R) * PowerSeries.X ^ 0 * D2
  have h0 := tauPrev_mul_denom 0 (1 : R) (uL := u0) (G := F2_step1 R) (D_next := D1)
    (N_next := N1) (by simp [u0]) h1
  let D0 := u0 * D1 - PowerSeries.X ^ (0 + 2) * N1
  let N0 := PowerSeries.C (1 : R) * PowerSeries.X ^ 0 * D1
  have hD0_const : PowerSeries.constantCoeff D0 = 1 := by
    dsimp [D0, D1, N1, D2, N2, D3, N3, u0, u1, u2, u3]
    simp
  have hF₀_D0 : F₀ * D0 = N0 := by
    dsimp [D0, N0, D1, N1, D2, N2, D3, N3, u0, u1, u2, u3]
    simp only [map_neg, map_ofNat, map_one, map_zero]
    linear_combination
      (1 - 4 * PowerSeries.X + 2 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3) * hF₀
  exact eq_of_mul_eq_of_constantCoeff_eq_one hD0_const h0 hF₀_D0

/-- Anti-periodicity $H_{n+6}(F(x, 2)) = -H_n(F(x, 2))$ for all $n \in \mathbb{N}$, proved by
four steps of Sulanke–Xin's transformation $\tau$. -/
theorem hankelDet_motzkinPowSeries_two_add_six (R : Type*) [CommRing R] (n : ℕ) :
    hankelDet (n + 6) (motzkinPowSeries R 2) = -hankelDet n (motzkinPowSeries R 2) := by
  rw [← F2_step0_eq R]
  have h0 := hankelDet_tauPrev_d0 (n + 5) (1 : R) (-2 : R) (F2_step1 R)
  have h1 := hankelDet_tauPrev_d0 (n + 4) (1 : R) (0 : R) (F2_step2 R)
  have h2 := hankelDet_tauPrev_d0 (n + 3) (1 : R) (-2 : R) (F2_step3 R)
  have h3 := hankelDet_tauPrev_d2 n (1 : R) (-2 : R) (-1 : R) (0 : R) (motzkinPowSeries R 2)
  change hankelDet (n + 5 + 1) (F2_step0 R) = -hankelDet n (F2_step0 R)
  rw [F2_step0, h0, one_pow, one_mul]
  change hankelDet (n + 4 + 1) (F2_step1 R) = -hankelDet n (F2_step0 R)
  rw [F2_step1, h1, one_pow, one_mul]
  change hankelDet (n + 3 + 1) (F2_step2 R) = -hankelDet n (F2_step0 R)
  rw [F2_step2, h2, one_pow, one_mul, F2_step3, h3, one_pow, F2_step0_eq R]
  ring

private theorem hankelDet_motzkinPowSeries_two_base (R : Type*) [CommRing R] :
    hankelDet 0 (motzkinPowSeries R 2) = 1 ∧
    hankelDet 1 (motzkinPowSeries R 2) = 1 ∧
    hankelDet 2 (motzkinPowSeries R 2) = 1 ∧
    hankelDet 3 (motzkinPowSeries R 2) = 1 ∧
    hankelDet 4 (motzkinPowSeries R 2) = 0 ∧
    hankelDet 5 (motzkinPowSeries R 2) = 0 := by
  have hstep0 : ∀ m : ℕ, hankelDet (m + 1) (motzkinPowSeries R 2) = hankelDet m (F2_step1 R) := by
    intro m
    rw [← F2_step0_eq R, F2_step0, hankelDet_tauPrev_d0, one_pow, one_mul]
  have hstep1 : ∀ m : ℕ, hankelDet (m + 1) (F2_step1 R) = hankelDet m (F2_step2 R) := by
    intro m
    rw [F2_step1, hankelDet_tauPrev_d0, one_pow, one_mul]
  have hstep2 : ∀ m : ℕ, hankelDet (m + 1) (F2_step2 R) = hankelDet m (F2_step3 R) := by
    intro m
    rw [F2_step2, hankelDet_tauPrev_d0, one_pow, one_mul]
  refine ⟨hankelDet_zero _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hstep0 0, hankelDet_zero]
  · rw [hstep0 1, hstep1 0, hankelDet_zero]
  · rw [hstep0 2, hstep1 1, hstep2 0, hankelDet_zero]
  · rw [hstep0 3, hstep1 2, hstep2 1, F2_step3]
    exact hankelDet_tauPrev_d2_eq_zero (by decide) (by decide) _ _ _
  · rw [hstep0 4, hstep1 3, hstep2 2, F2_step3]
    exact hankelDet_tauPrev_d2_eq_zero (by decide) (by decide) _ _ _

/-- Period-$12$ invariance $H_{n+12}(F(x, 2)) = H_n(F(x, 2))$. -/
theorem hankelDet_motzkinPowSeries_two_add_twelve (R : Type*) [CommRing R] (n : ℕ) :
    hankelDet (n + 12) (motzkinPowSeries R 2) = hankelDet n (motzkinPowSeries R 2) := by
  have h1 := hankelDet_motzkinPowSeries_two_add_six R (n + 6)
  have h2 := hankelDet_motzkinPowSeries_two_add_six R n
  have heq : n + 12 = n + 6 + 6 := by omega
  rw [heq, h1, h2, neg_neg]

private theorem hankelDet_motzkinPowSeries_two_mod_twelve (R : Type*) [CommRing R] (n : ℕ) :
    hankelDet n (motzkinPowSeries R 2) = hankelDet (n % 12) (motzkinPowSeries R 2) := by
  have hdiv : ∀ q r : ℕ,
      hankelDet (r + 12 * q) (motzkinPowSeries R 2) = hankelDet r (motzkinPowSeries R 2) := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have heq : r + 12 * (q + 1) = (r + 12 * q) + 12 := by omega
      rw [heq, hankelDet_motzkinPowSeries_two_add_twelve, ih]
  have hn : n = n % 12 + 12 * (n / 12) := (Nat.mod_add_div n 12).symm
  conv_lhs => rw [hn]
  exact hdiv (n / 12) (n % 12)

/-- **Theorem 1, Part 1** (`\label{example-F3}`, `main.tex:179-185`):
for every $n \in \mathbb{N}$ and any commutative ring $R$,
$H_n(F(x, 2)) = 1$ when $n \bmod 12 \in \{0, 1, 2, 3\}$,
$0$ when $n \bmod 12 \in \{4, 5, 10, 11\}$, and
$-1$ when $n \bmod 12 \in \{6, 7, 8, 9\}$. -/
theorem theorem1_part1 (R : Type*) [CommRing R] (n : ℕ) :
    hankelDet n (motzkinPowSeries R 2) = hankelF2Value R n := by
  rw [hankelDet_motzkinPowSeries_two_mod_twelve R n]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hankelDet_motzkinPowSeries_two_base R
  have h6 : hankelDet 6 (motzkinPowSeries R 2) = -1 := by
    simpa [h0] using hankelDet_motzkinPowSeries_two_add_six R 0
  have h7 : hankelDet 7 (motzkinPowSeries R 2) = -1 := by
    simpa [h1] using hankelDet_motzkinPowSeries_two_add_six R 1
  have h8 : hankelDet 8 (motzkinPowSeries R 2) = -1 := by
    simpa [h2] using hankelDet_motzkinPowSeries_two_add_six R 2
  have h9 : hankelDet 9 (motzkinPowSeries R 2) = -1 := by
    simpa [h3] using hankelDet_motzkinPowSeries_two_add_six R 3
  have h10 : hankelDet 10 (motzkinPowSeries R 2) = 0 := by
    simpa [h4] using hankelDet_motzkinPowSeries_two_add_six R 4
  have h11 : hankelDet 11 (motzkinPowSeries R 2) = 0 := by
    simpa [h5] using hankelDet_motzkinPowSeries_two_add_six R 5
  unfold hankelF2Value
  have hlt : n % 12 < 12 := Nat.mod_lt n (by decide)
  have hm : n % 12 = 0 ∨ n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 3 ∨ n % 12 = 4 ∨ n % 12 = 5 ∨
      n % 12 = 6 ∨ n % 12 = 7 ∨ n % 12 = 8 ∨ n % 12 = 9 ∨ n % 12 = 10 ∨ n % 12 = 11 := by
    omega
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp [h, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

/-! ### 3. Case $r = 3$: Section 3.1 (`main.tex:384-422`) and Theorem 1, Part 2 (`main.tex:189`) -/

/-- The parameterized series family
$F_1^{(p)}(x) = -\frac{p+1}{p} x + x^4 F(x, 3) \in \mathbb{Q}⟦X⟧$ from Section 3.1
(`main.tex:400`). -/
def sec3_F3_F1 (p : ℚ) : ℚ⟦X⟧ :=
  PowerSeries.C (-(p + 1) / p) * PowerSeries.X + PowerSeries.X ^ 4 * motzkinPowSeries ℚ 3

/-- The intermediate series $F_2^{(p)}(x)$ in the order-$2$ shifted-periodic continued fraction
$F_1^{(p)} \xrightarrow{\tau} F_2^{(p)} \xrightarrow{\tau} F_1^{(p+1)}$ of Section 3.1
(`main.tex:392, 408-409`). -/
def sec3_F3_F2 (p : ℚ) : ℚ⟦X⟧ :=
  tauPrev 0 (-p / (p + 1)) (1 + PowerSeries.C (-3 : ℚ) * PowerSeries.X) (sec3_F3_F1 (p + 1))

/-- For any nonzero $p \in \mathbb{Q}$, $F_1^{(p)}(x)$ satisfies the quadratic functional equation
of Section 3.1 (`main.tex:400`). -/
theorem sec3_F3_F1_functional_eq {p : ℚ} (hp : p ≠ 0) :
    sec3_F3_F1 p *
      (PowerSeries.C (p ^ 2) * PowerSeries.X ^ 2 * sec3_F3_F1 p +
        PowerSeries.C (2 * p) * PowerSeries.X ^ 3 +
        PowerSeries.C (3 * p ^ 2) * PowerSeries.X - PowerSeries.C (p ^ 2)) =
    -PowerSeries.X *
      (PowerSeries.X ^ 3 + PowerSeries.C (3 * p * (p + 1)) * PowerSeries.X -
        PowerSeries.C (p * (p + 1))) := by
  have hF3 := motzkinPowSeries_functional_eq_three ℚ
  have hp_inv : PowerSeries.C (-(p + 1) / p) * PowerSeries.C p = -(PowerSeries.C p + 1) := by
    rw [← map_mul, ← map_one (PowerSeries.C : ℚ →+* ℚ⟦X⟧), ← map_add, ← map_neg]
    congr 1
    field_simp [hp]
  dsimp [sec3_F3_F1]
  simp only [map_mul, map_add, map_pow, map_ofNat, map_one]
  linear_combination
    ((PowerSeries.C (-(p + 1) / p) * PowerSeries.C p + 1 - PowerSeries.C p) *
        PowerSeries.X ^ 4 +
      3 * PowerSeries.C p * PowerSeries.X ^ 2 -
      PowerSeries.C p * PowerSeries.X +
      2 * PowerSeries.C p * PowerSeries.X ^ 7 * motzkinPowSeries ℚ 3) * hp_inv -
    PowerSeries.C p ^ 2 * PowerSeries.X ^ 4 * hF3

/-- Equation \eqref{e-3G0} (`main.tex:396`):
$H_k(F(x, 3)) = H_{k-1}(F_1^{(1)})$ for all $k \ge 1$ (stated for $k = m + 1$). -/
theorem sec3_eq_3G0 (m : ℕ) :
    hankelDet (m + 1) (motzkinPowSeries ℚ 3) = hankelDet m (sec3_F3_F1 1) := by
  let F₀ := motzkinPowSeries ℚ 3
  let uL : ℚ⟦X⟧ := 1 + PowerSeries.C (-3 : ℚ) * PowerSeries.X
  let B : ℚ⟦X⟧ := uL - PowerSeries.X ^ (0 + 2) * sec3_F3_F1 1
  have hBF₀ : B * F₀ = 1 := by
    dsimp [B, uL, sec3_F3_F1, F₀]
    have h := motzkinPowSeries_functional_eq_three ℚ
    have hc : PowerSeries.C (-(1 + 1) / (1 : ℚ)) = -2 := by
      rw [show -(1 + 1) / (1 : ℚ) = -2 by norm_num, map_neg, map_ofNat]
    rw [hc]
    simp only [map_neg, map_ofNat]
    linear_combination h
  have hB0 : PowerSeries.constantCoeff B = 1 := by
    dsimp [B, uL]
    simp
  have hF₀0 : PowerSeries.constantCoeff F₀ = 1 := constantCoeff_motzkinPowSeries ℚ 3
  have hstep := hankelDet_tau_step m (1 : ℚ) (F := F₀) (F₀ := F₀) (B := B) (uL := uL)
    (G := sec3_F3_F1 1) (by simp) hBF₀ rfl hB0 hF₀0 (coeff_add_two_one_add_C_mul_X (-3 : ℚ))
  have hm : 0 + 1 + m = m + 1 := by omega
  rw [hm] at hstep
  simpa [F₀] using hstep

/-- Second step of Section 3.1 (`main.tex:409`):
for $p + 1 \ne 0$,
$H_{m+1}(F_2^{(p)}) = \left(-\frac{p}{p+1}\right)^{m+1} H_m(F_1^{(p+1)})$. -/
theorem sec3_F3_step2 {p : ℚ} (_hp1 : p + 1 ≠ 0) (m : ℕ) :
    hankelDet (m + 1) (sec3_F3_F2 p) =
      (-p / (p + 1)) ^ (m + 1) * hankelDet m (sec3_F3_F1 (p + 1)) :=
  hankelDet_tauPrev_d0 m (-p / (p + 1)) (-3 : ℚ) (sec3_F3_F1 (p + 1))

/-- First step of Section 3.1 (`main.tex:408`):
for $p \ne 0$ and $p + 1 \ne 0$,
$H_{m+2}(F_1^{(p)}) = -\left(-\frac{p+1}{p}\right)^{m+2} H_m(F_2^{(p)})$. -/
theorem sec3_F3_step1 {p : ℚ} (hp : p ≠ 0) (hp1 : p + 1 ≠ 0) (m : ℕ) :
    hankelDet (m + 2) (sec3_F3_F1 p) =
      -(-(p + 1) / p) ^ (m + 2) * hankelDet m (sec3_F3_F2 p) := by
  let F₀ := motzkinPowSeries ℚ 3
  let F₁₀ : ℚ⟦X⟧ := 1 - PowerSeries.C (p / (p + 1)) * PowerSeries.X ^ 3 * F₀
  let B₁ : ℚ⟦X⟧ := 1 - PowerSeries.X ^ (1 + 2) * sec3_F3_F2 p
  have hF₁ : sec3_F3_F1 p = PowerSeries.C (-(p + 1) / p) * (PowerSeries.X ^ 1 * F₁₀) := by
    dsimp [sec3_F3_F1, F₁₀, F₀]
    have hmul : PowerSeries.C (-(p + 1) / p) * PowerSeries.C (p / (p + 1)) = -1 := by
      rw [← map_mul]
      have hq : -(p + 1) / p * (p / (p + 1)) = -1 := by
        field_simp [hp, hp1]
      rw [hq, map_neg, map_one]
    calc
      PowerSeries.C (-(p + 1) / p) * PowerSeries.X + PowerSeries.X ^ 4 * motzkinPowSeries ℚ 3
        = PowerSeries.C (-(p + 1) / p) * PowerSeries.X -
            (-1 : ℚ⟦X⟧) * PowerSeries.X ^ 4 * motzkinPowSeries ℚ 3 := by ring
      _ = PowerSeries.C (-(p + 1) / p) * PowerSeries.X -
            (PowerSeries.C (-(p + 1) / p) * PowerSeries.C (p / (p + 1))) *
              PowerSeries.X ^ 4 * motzkinPowSeries ℚ 3 := by rw [hmul]
      _ = PowerSeries.C (-(p + 1) / p) *
            (PowerSeries.X ^ 1 *
              (1 - PowerSeries.C (p / (p + 1)) * PowerSeries.X ^ 3 * motzkinPowSeries ℚ 3)) := by
          ring
  have hB₁F₁₀ : B₁ * F₁₀ = 1 := by
    let u2 : ℚ⟦X⟧ := 1 + PowerSeries.C (-3 : ℚ) * PowerSeries.X
    let B₂ : ℚ⟦X⟧ := u2 * 1 - PowerSeries.X ^ (0 + 2) * sec3_F3_F1 (p + 1)
    have hB₂_const : PowerSeries.constantCoeff B₂ = 1 := by
      dsimp [B₂, u2]
      simp
    have h2 := tauPrev_mul_denom 0 (-p / (p + 1)) (uL := u2) (G := sec3_F3_F1 (p + 1))
      (D_next := 1) (N_next := sec3_F3_F1 (p + 1)) (by simp [u2]) (mul_one _)
    change sec3_F3_F2 p * B₂ = PowerSeries.C (-p / (p + 1)) * PowerSeries.X ^ 0 * 1 at h2
    have hF3 := motzkinPowSeries_functional_eq_three ℚ
    have hB₂_eq :
        B₂ = (1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 3 - PowerSeries.X ^ 6 * F₀) -
          PowerSeries.C (p / (p + 1)) * PowerSeries.X ^ 3 := by
      dsimp [B₂, u2, sec3_F3_F1, F₀]
      have hcoeff :
          PowerSeries.C (-(p + 1 + 1) / (p + 1)) =
            PowerSeries.C (p / (p + 1)) - 2 := by
        rw [← map_ofNat (PowerSeries.C : ℚ →+* ℚ⟦X⟧) 2, ← map_sub]
        congr 1
        field_simp [hp1]
        ring
      rw [hcoeff]
      simp only [map_neg, map_ofNat]
      ring
    have hF₀_B₂ : F₀ * B₂ = F₁₀ := by
      dsimp [F₁₀, F₀] at hB₂_eq ⊢
      rw [hB₂_eq]
      linear_combination hF3
    have hneg : PowerSeries.C (-p / (p + 1)) = -PowerSeries.C (p / (p + 1)) := by
      rw [neg_div, map_neg]
    have hmul1 : (B₁ * F₁₀) * B₂ = B₂ := by
      dsimp [B₁]
      rw [hneg] at h2
      linear_combination -PowerSeries.X ^ 3 * F₁₀ * h2 -
        PowerSeries.C (p / (p + 1)) * PowerSeries.X ^ 3 * hF₀_B₂
    have hmul2 : (1 : ℚ⟦X⟧) * B₂ = B₂ := one_mul B₂
    exact eq_of_mul_eq_of_constantCoeff_eq_one hB₂_const hmul1 hmul2
  have hB₁0 : PowerSeries.constantCoeff B₁ = 1 := by
    dsimp [B₁]
    simp
  have hF₁₀0 : PowerSeries.constantCoeff F₁₀ = 1 := by
    dsimp [F₁₀]
    simp
  have hstep := hankelDet_tau_step m (-(p + 1) / p) (d := 1)
    (F := sec3_F3_F1 p) (F₀ := F₁₀) (B := B₁) (uL := 1) (G := sec3_F3_F2 p)
    hF₁ hB₁F₁₀ rfl hB₁0 hF₁₀0 coeff_add_three_one
  have hm : 1 + 1 + m = m + 2 := by omega
  rw [hm] at hstep
  have hchoose : (1 + 1).choose 2 = 1 := by decide
  rw [hchoose] at hstep
  linear_combination hstep

/-- Combined recursion of Section 3.1 (`main.tex:412`):
for $p \ne 0$ and $p + 1 \ne 0$,
$H_{m+3}(F_1^{(p)}) = -\left(\frac{p+1}{p}\right)^2 H_m(F_1^{(p+1)})$. -/
theorem sec3_F3_recursion {p : ℚ} (hp : p ≠ 0) (hp1 : p + 1 ≠ 0) (m : ℕ) :
    hankelDet (m + 3) (sec3_F3_F1 p) =
      -((p + 1) / p) ^ 2 * hankelDet m (sec3_F3_F1 (p + 1)) := by
  have h1 := sec3_F3_step1 hp hp1 (m + 1)
  have h2 := sec3_F3_step2 hp1 m
  have hm : m + 1 + 2 = m + 3 := by omega
  rw [hm] at h1
  rw [h1, h2]
  have hcancel : (-(p + 1) / p) * (-p / (p + 1)) = 1 := by
    field_simp [hp, hp1]
  have hpow :
      (-(p + 1) / p) ^ (m + 3) * (-p / (p + 1)) ^ (m + 1) = ((p + 1) / p) ^ 2 := by
    have hexp : m + 3 = (m + 1) + 2 := by omega
    rw [hexp, pow_add, mul_right_comm, ← mul_pow, hcancel, one_pow, one_mul]
    ring
  linear_combination -hankelDet m (sec3_F3_F1 (p + 1)) * hpow

/-- Telescoping shift formula for $F_1^{(p)}$: for any $p > 0$, $n, j \in \mathbb{N}$,
$H_{3n+j}(F_1^{(p)}) = (-1)^n \left(\frac{p+n}{p}\right)^2 H_j(F_1^{(p+n)})$. -/
theorem sec3_F3_shift_general :
    ∀ (n : ℕ) {p : ℚ} (_hp : 0 < p) (j : ℕ),
      hankelDet (3 * n + j) (sec3_F3_F1 p) =
        (-1 : ℚ) ^ n * ((p + n) / p) ^ 2 * hankelDet j (sec3_F3_F1 (p + n))
  | 0, p, hp, j => by
    have hp0 : p ≠ 0 := ne_of_gt hp
    simp [div_self hp0]
  | n + 1, p, hp, j => by
    have hp0 : p ≠ 0 := ne_of_gt hp
    have hp1_pos : 0 < p + 1 := by linarith
    have hp1 : p + 1 ≠ 0 := ne_of_gt hp1_pos
    have hidx : 3 * (n + 1) + j = (3 * n + j) + 3 := by omega
    rw [hidx, sec3_F3_recursion hp0 hp1 (3 * n + j),
      sec3_F3_shift_general n hp1_pos j]
    push_cast
    have hadd : p + 1 + (n : ℚ) = p + ((n : ℚ) + 1) := by ring
    rw [hadd]
    have hmul : ((p + 1) / p) ^ 2 * ((p + ((n : ℚ) + 1)) / (p + 1)) ^ 2 =
        ((p + ((n : ℚ) + 1)) / p) ^ 2 := by
      field_simp [hp0, hp1]
    rw [pow_succ (-1 : ℚ) n]
    linear_combination (-1 : ℚ) ^ n * (-1 : ℚ) *
      hankelDet j (sec3_F3_F1 (p + ((n : ℚ) + 1))) * hmul

/-- Equation \eqref{e-3G3n} (`main.tex:415`):
for all $n, j \in \mathbb{N}$,
$H_{3n+j}(F_1^{(1)}) = (-1)^n (n + 1)^2 H_j(F_1^{(n+1)})$. -/
theorem sec3_eq_3G3n (n j : ℕ) :
    hankelDet (3 * n + j) (sec3_F3_F1 1) =
      (-1 : ℚ) ^ n * ((n : ℚ) + 1) ^ 2 * hankelDet j (sec3_F3_F1 ((n : ℚ) + 1)) := by
  have h := sec3_F3_shift_general n (p := 1) (by norm_num) j
  have h1 : (1 : ℚ) + (n : ℚ) = (n : ℚ) + 1 := add_comm _ _
  rw [h1, div_one] at h
  exact h

/-- Initial values of $H_j(F_1^{(n+1)})$ for $j = 0, 1, 2$ (`main.tex:419`, with the negative sign
on $H_2(F_1^{(n+1)}) = -\left(\frac{n+2}{n+1}\right)^2$ since $[x^0] F_1^{(n+1)} = 0$). -/
theorem sec3_F3_initial_values (n : ℕ) :
    hankelDet 0 (sec3_F3_F1 ((n : ℚ) + 1)) = 1 ∧
    hankelDet 1 (sec3_F3_F1 ((n : ℚ) + 1)) = 0 ∧
    hankelDet 2 (sec3_F3_F1 ((n : ℚ) + 1)) = -(((n : ℚ) + 2) / ((n : ℚ) + 1)) ^ 2 := by
  have hconst : PowerSeries.constantCoeff (sec3_F3_F1 ((n : ℚ) + 1)) = 0 := by
    dsimp [sec3_F3_F1]
    simp
  refine ⟨hankelDet_zero _, ?_, ?_⟩
  · rw [hankelDet_one, hconst]
  · rw [hankelDet_two_of_constantCoeff_eq_zero hconst]
    have hcoeff1 :
        PowerSeries.coeff 1 (sec3_F3_F1 ((n : ℚ) + 1)) =
          -(((n : ℚ) + 2) / ((n : ℚ) + 1)) := by
      dsimp [sec3_F3_F1]
      simp [PowerSeries.coeff_X_pow_mul']
      ring
    rw [hcoeff1]
    ring

/-- **Theorem 1, Part 2** over $\mathbb{Q}$ (`\label{example-F3}`, `main.tex:189`):
for every $n \in \mathbb{N}$,
$H_{3n}(F(x, 3)) = (-1)^n (n + 1)^2$,
$H_{3n+1}(F(x, 3)) = (-1)^n (n + 1)^2$, and
$H_{3n+2}(F(x, 3)) = 0$. -/
theorem theorem1_part2_rat (n : ℕ) :
    hankelDet (3 * n) (motzkinPowSeries ℚ 3) = (-1 : ℚ) ^ n * ((n : ℚ) + 1) ^ 2 ∧
    hankelDet (3 * n + 1) (motzkinPowSeries ℚ 3) = (-1 : ℚ) ^ n * ((n : ℚ) + 1) ^ 2 ∧
    hankelDet (3 * n + 2) (motzkinPowSeries ℚ 3) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · cases n with
    | zero =>
      simp
    | succ m =>
      have hidx : 3 * (m + 1) = (3 * m + 2) + 1 := by omega
      rw [hidx, sec3_eq_3G0 (3 * m + 2), sec3_eq_3G3n m 2, (sec3_F3_initial_values m).2.2]
      have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
      push_cast
      rw [pow_succ (-1 : ℚ) m]
      field_simp [hm1]
      ring
  · rw [sec3_eq_3G0 (3 * n)]
    have h := sec3_eq_3G3n n 0
    rw [add_zero] at h
    rw [h, (sec3_F3_initial_values n).1, mul_one]
  · have hidx : 3 * n + 2 = (3 * n + 1) + 1 := by omega
    rw [hidx, sec3_eq_3G0 (3 * n + 1), sec3_eq_3G3n n 1, (sec3_F3_initial_values n).2.1,
      mul_zero]

/-- Ring homomorphisms preserve `hankelDet` of `motzkinPowSeries`. -/
theorem map_hankelDet_motzkinPowSeries {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (r n : ℕ) :
    f (hankelDet n (motzkinPowSeries R r)) = hankelDet n (motzkinPowSeries S r) := by
  rw [hankelDet_def, hankelDet_def, RingHom.map_det]
  congr 1
  ext i j
  simp

/-- **Theorem 1, Part 2** (`\label{example-F3}`, `main.tex:189`) in any commutative ring $R$:
for every $n \in \mathbb{N}$,
$H_{3n}(F(x, 3)) = (-1)^n (n + 1)^2$,
$H_{3n+1}(F(x, 3)) = (-1)^n (n + 1)^2$, and
$H_{3n+2}(F(x, 3)) = 0$. -/
theorem theorem1_part2 (R : Type*) [CommRing R] (n : ℕ) :
    hankelDet (3 * n) (motzkinPowSeries R 3) = (-1 : R) ^ n * ((n : R) + 1) ^ 2 ∧
    hankelDet (3 * n + 1) (motzkinPowSeries R 3) = (-1 : R) ^ n * ((n : R) + 1) ^ 2 ∧
    hankelDet (3 * n + 2) (motzkinPowSeries R 3) = 0 := by
  obtain ⟨h0, h1, h2⟩ := theorem1_part2_rat n
  have hZ0 : hankelDet (3 * n) (motzkinPowSeries ℤ 3) = (-1 : ℤ) ^ n * ((n : ℤ) + 1) ^ 2 := by
    apply Int.cast_injective (α := ℚ)
    have hmap := map_hankelDet_motzkinPowSeries (Int.castRingHom ℚ) 3 (3 * n)
    simpa [h0] using hmap
  have hZ1 : hankelDet (3 * n + 1) (motzkinPowSeries ℤ 3) = (-1 : ℤ) ^ n * ((n : ℤ) + 1) ^ 2 := by
    apply Int.cast_injective (α := ℚ)
    have hmap := map_hankelDet_motzkinPowSeries (Int.castRingHom ℚ) 3 (3 * n + 1)
    simpa [h1] using hmap
  have hZ2 : hankelDet (3 * n + 2) (motzkinPowSeries ℤ 3) = 0 := by
    apply Int.cast_injective (α := ℚ)
    have hmap := map_hankelDet_motzkinPowSeries (Int.castRingHom ℚ) 3 (3 * n + 2)
    simpa [h2] using hmap
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_hankelDet_motzkinPowSeries (Int.castRingHom R) 3 (3 * n), hZ0]
    simp
  · rw [← map_hankelDet_motzkinPowSeries (Int.castRingHom R) 3 (3 * n + 1), hZ1]
    simp
  · rw [← map_hankelDet_motzkinPowSeries (Int.castRingHom R) 3 (3 * n + 2), hZ2, map_zero]

end Papers.arxiv_2502_21050

end
