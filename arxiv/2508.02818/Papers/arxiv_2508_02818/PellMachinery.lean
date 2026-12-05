module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsz Ho Chan, Laura Holmes, Michael Liu,
   Jose Villarreal, "Numbers with Four Close Factorizations", arXiv:2508.02818,
   https://arxiv.org/abs/2508.02818v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02818.BasicObservations

import Mathlib.Tactic

/-!
# General Pell-Equation Machinery for Four Close Factorizations

Transformation of four close factorizations $n = A B = (A + a_i)(B - b_i)$ ($i \in \{0, 1, 2\}$)
into generalized Pell equations $d_b k \beta_1^2 - d_a m \alpha_1^2 = D_{31}(D_{31} - D_{21})$,
together with divisibility properties, parameter relations, exact closeness ratio formulas, and
polynomial growth bounds on $a_2$ and $n$ in terms of $\alpha_1$ when all skews are at most $5$.

## Main declarations

- `Papers.arxiv_2508_02818.da`, `Papers.arxiv_2508_02818.db`,
  `Papers.arxiv_2508_02818.alpha1`, `Papers.arxiv_2508_02818.alpha2`,
  `Papers.arxiv_2508_02818.beta1`, `Papers.arxiv_2508_02818.beta2`: greatest common divisors
  $d_a = \gcd(a_0, a_1)$, $d_b = \gcd(b_0, b_1)$ and reduced shift quotients.
- `Papers.arxiv_2508_02818.pellK`, `Papers.arxiv_2508_02818.pellM`: integer Pell parameters
  $k = D_{31}(a_2 - a_1) / \beta_1$ and $m = D_{31}(b_2 - b_1) / \alpha_1$.
- `Papers.arxiv_2508_02818.one_le_da`, `Papers.arxiv_2508_02818.one_le_db`,
  `Papers.arxiv_2508_02818.a0_eq_da_mul_alpha1`,
  `Papers.arxiv_2508_02818.a1_eq_da_mul_alpha2`,
  `Papers.arxiv_2508_02818.b0_eq_db_mul_beta1`,
  `Papers.arxiv_2508_02818.b1_eq_db_mul_beta2`, `Papers.arxiv_2508_02818.one_le_alpha1`,
  `Papers.arxiv_2508_02818.one_le_alpha2`, `Papers.arxiv_2508_02818.one_le_beta1`,
  `Papers.arxiv_2508_02818.one_le_beta2`, `Papers.arxiv_2508_02818.coprime_alpha`,
  `Papers.arxiv_2508_02818.coprime_beta`: positivity, factorization, and coprimality of the
  reduced shifts.
- `Papers.arxiv_2508_02818.da_mul_db_dvd_D21`,
  `Papers.arxiv_2508_02818.D21_eq_da_mul_db_mul`: divisibility $d_a d_b \mid D_{21}$ and
  reduced skew identity.
- `Papers.arxiv_2508_02818.beta1_mul_pellK`, `Papers.arxiv_2508_02818.beta2_mul_pellK`,
  `Papers.arxiv_2508_02818.one_le_pellK`, `Papers.arxiv_2508_02818.alpha1_mul_pellM`,
  `Papers.arxiv_2508_02818.alpha2_mul_pellM`, `Papers.arxiv_2508_02818.one_le_pellM`,
  `Papers.arxiv_2508_02818.pellM_mul_db_lt_pellK_mul_da`,
  `Papers.arxiv_2508_02818.D21_mul_pellK_mul_pellM`: defining identities, positivity,
  inequality $m d_b < k d_a$, and product formula for $k m$.
- `Papers.arxiv_2508_02818.D21_mul_a2_eq`, `Papers.arxiv_2508_02818.D21_mul_b2_eq`,
  `Papers.arxiv_2508_02818.alpha2_pell_eq`, `Papers.arxiv_2508_02818.beta2_pell_eq`,
  `Papers.arxiv_2508_02818.a2_mul_D31_sub_D21`: linear expressions for $a_2, b_2, \alpha_2,
  \beta_2$ in terms of $\alpha_1, \beta_1, k, m$.
- `Papers.arxiv_2508_02818.pell_eq`, `Papers.arxiv_2508_02818.da_eq_one_of_D21_eq_one`,
  `Papers.arxiv_2508_02818.db_eq_one_of_D21_eq_one`,
  `Papers.arxiv_2508_02818.pellM_lt_pellK_of_D21_eq_one`,
  `Papers.arxiv_2508_02818.pell_eq_of_D21_eq_one`: generalized Pell equation and its
  $D_{21} = 1$ specialization.
- `Papers.arxiv_2508_02818.ratioFour_temp_pell`,
  `Papers.arxiv_2508_02818.ratioFour_exact_pell`: exact formulas for $R_4$ in terms of Pell
  parameters.
- `Papers.arxiv_2508_02818.a2_le_of_skew_le_five`,
  `Papers.arxiv_2508_02818.n_lt_of_skew_le_five`: explicit bounds $a_2 \le 1148 \alpha_1$ and
  $n < (1148 \alpha_1)^6$ when $D_{21}, D_{31}, D_{32} \le 5$.

## Source correspondence

- `4CloseFactors.tex` (`arXiv:2508.02818v1`):
  - Section 3:
    `da_eq_one_of_D21_eq_one`, `db_eq_one_of_D21_eq_one`, `pellM_lt_pellK_of_D21_eq_one`,
    `pell_eq_of_D21_eq_one`.
  - Section 4 (`\label{definitions}` through `\label{pell-1-g}`): `da`, `db`, `alpha1`, `alpha2`,
    `beta1`, `beta2`, `pellK`, `pellM`, `da_mul_db_dvd_D21`, `D21_eq_da_mul_db_mul`,
    `beta1_mul_pellK`, `beta2_mul_pellK`, `alpha1_mul_pellM`, `alpha2_mul_pellM`,
    `pellM_mul_db_lt_pellK_mul_da`, `D21_mul_pellK_mul_pellM`, `D21_mul_a2_eq`, `D21_mul_b2_eq`,
    `alpha2_pell_eq`, `beta2_pell_eq`, `pell_eq`.
  - Section 8 (`\label{a3-new}`, lines 920--944): `a2_mul_D31_sub_D21`,
    `ratioFour_temp_pell`, `ratioFour_exact_pell`, `a2_le_of_skew_le_five`,
    `n_lt_of_skew_le_five`.

## Formalization notes

In `4CloseFactors.tex`, Section 4 proves
$k > \frac{d_b}{d_a} m$, whereas the column headers of Tables 6--16 print
$k > \frac{d_a}{d_b} m$ as a typographical slip while using $k > \frac{d_b}{d_a} m$ in the
table entries.
-/

@[expose] public section

namespace Papers.arxiv_2508_02818

/-! ### Reduced shift definitions and Pell parameters -/

/-- Greatest common divisor $d_a = \gcd(a_0, a_1)$ of the first two upper shifts (in $0$-based
indexing). -/
def da (a : Fin 3 → ℤ) : ℤ := (Int.gcd (a 0) (a 1) : ℤ)

/-- Unfolding identity for `da`. -/
theorem da_def (a : Fin 3 → ℤ) : da a = (Int.gcd (a 0) (a 1) : ℤ) :=
  rfl

/-- Greatest common divisor $d_b = \gcd(b_0, b_1)$ of the first two lower shifts (in $0$-based
indexing). -/
def db (b : Fin 3 → ℤ) : ℤ := (Int.gcd (b 0) (b 1) : ℤ)

/-- Unfolding identity for `db`. -/
theorem db_def (b : Fin 3 → ℤ) : db b = (Int.gcd (b 0) (b 1) : ℤ) :=
  rfl

/-- Reduced first upper shift $\alpha_1 = a_0 / d_a$ (in $0$-based indexing). -/
def alpha1 (a : Fin 3 → ℤ) : ℤ := a 0 / da a

/-- Unfolding identity for `alpha1`. -/
theorem alpha1_def (a : Fin 3 → ℤ) : alpha1 a = a 0 / da a :=
  rfl

/-- Reduced second upper shift $\alpha_2 = a_1 / d_a$ (in $0$-based indexing). -/
def alpha2 (a : Fin 3 → ℤ) : ℤ := a 1 / da a

/-- Unfolding identity for `alpha2`. -/
theorem alpha2_def (a : Fin 3 → ℤ) : alpha2 a = a 1 / da a :=
  rfl

/-- Reduced first lower shift $\beta_1 = b_0 / d_b$ (in $0$-based indexing). -/
def beta1 (b : Fin 3 → ℤ) : ℤ := b 0 / db b

/-- Unfolding identity for `beta1`. -/
theorem beta1_def (b : Fin 3 → ℤ) : beta1 b = b 0 / db b :=
  rfl

/-- Reduced second lower shift $\beta_2 = b_1 / d_b$ (in $0$-based indexing). -/
def beta2 (b : Fin 3 → ℤ) : ℤ := b 1 / db b

/-- Unfolding identity for `beta2`. -/
theorem beta2_def (b : Fin 3 → ℤ) : beta2 b = b 1 / db b :=
  rfl

/-- First generalized Pell parameter $k = D_{31} (a_2 - a_1) / \beta_1$ (in $0$-based indexing). -/
def pellK (a b : Fin 3 → ℤ) : ℤ := skew (k := 4) a b 2 0 * (a 2 - a 1) / beta1 b

/-- Unfolding identity for `pellK`. -/
theorem pellK_def (a b : Fin 3 → ℤ) :
    pellK a b = skew (k := 4) a b 2 0 * (a 2 - a 1) / beta1 b :=
  rfl

/-- Second generalized Pell parameter $m = D_{31} (b_2 - b_1) / \alpha_1$ (in $0$-based
indexing). -/
def pellM (a b : Fin 3 → ℤ) : ℤ := skew (k := 4) a b 2 0 * (b 2 - b 1) / alpha1 a

/-- Unfolding identity for `pellM`. -/
theorem pellM_def (a b : Fin 3 → ℤ) :
    pellM a b = skew (k := 4) a b 2 0 * (b 2 - b 1) / alpha1 a :=
  rfl

/-! ### Basic properties of reduced shifts -/

private lemma one_le_gcd_of_pos {x y : ℤ} (hx : 0 < x) : 1 ≤ (Int.gcd x y : ℤ) := by
  have hg : 0 < Int.gcd x y := Nat.gcd_pos_of_pos_left y.natAbs (Int.natAbs_pos.mpr hx.ne')
  exact Int.ofNat_le.mpr hg

private lemma coprime_div_gcd_of_pos {x y : ℤ} (hx : 0 < x) :
    Nat.Coprime (x / (Int.gcd x y : ℤ)).natAbs (y / (Int.gcd x y : ℤ)).natAbs := by
  set g : ℕ := Int.gcd x y
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y.natAbs (Int.natAbs_pos.mpr hx.ne')
  have hx_eq : x = (g : ℤ) * (x / (g : ℤ)) :=
    (Int.mul_ediv_cancel' (Int.gcd_dvd_left x y)).symm
  have hy_eq : y = (g : ℤ) * (y / (g : ℤ)) :=
    (Int.mul_ediv_cancel' (Int.gcd_dvd_right x y)).symm
  have hx_abs : x.natAbs = g * (x / (g : ℤ)).natAbs := by
    calc
      x.natAbs = ((g : ℤ) * (x / (g : ℤ))).natAbs := congrArg Int.natAbs hx_eq
      _ = (g : ℤ).natAbs * (x / (g : ℤ)).natAbs := Int.natAbs_mul _ _
      _ = g * (x / (g : ℤ)).natAbs := by simp
  have hy_abs : y.natAbs = g * (y / (g : ℤ)).natAbs := by
    calc
      y.natAbs = ((g : ℤ) * (y / (g : ℤ))).natAbs := congrArg Int.natAbs hy_eq
      _ = (g : ℤ).natAbs * (y / (g : ℤ)).natAbs := Int.natAbs_mul _ _
      _ = g * (y / (g : ℤ)).natAbs := by simp
  have hgcd : g = g * Nat.gcd (x / (g : ℤ)).natAbs (y / (g : ℤ)).natAbs := by
    calc
      g = Nat.gcd x.natAbs y.natAbs := rfl
      _ = Nat.gcd (g * (x / (g : ℤ)).natAbs) (g * (y / (g : ℤ)).natAbs) := by
          rw [hx_abs, hy_abs]
      _ = g * Nat.gcd (x / (g : ℤ)).natAbs (y / (g : ℤ)).natAbs :=
          Nat.gcd_mul_left g _ _
  have hgcd_one : Nat.gcd (x / (g : ℤ)).natAbs (y / (g : ℤ)).natAbs = 1 :=
    mul_left_cancel₀ hg.ne' (hgcd.symm.trans (mul_one g).symm)
  exact hgcd_one

/-- Positivity $1 \le d_a$ for any four close factorizations. -/
theorem one_le_da {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) : 1 ≤ da a :=
  one_le_gcd_of_pos (h.one_le_a 0)

/-- Positivity $1 \le d_b$ for any four close factorizations. -/
theorem one_le_db {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) : 1 ≤ db b :=
  one_le_gcd_of_pos (h.one_le_b 0)

/-- Factorization $a_0 = d_a \alpha_1$ (in $0$-based indexing). -/
theorem a0_eq_da_mul_alpha1 {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) : a 0 = da a * alpha1 a := by
  rcases Int.gcd_dvd_left (a 0) (a 1) with ⟨q, hq⟩
  have hdiv : da a * q / da a = q :=
    Int.mul_ediv_cancel_left q (Int.ne_of_gt (one_le_da h))
  rw [alpha1_def, hq, ← da_def, hdiv]

/-- Factorization $a_1 = d_a \alpha_2$ (in $0$-based indexing). -/
theorem a1_eq_da_mul_alpha2 {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) : a 1 = da a * alpha2 a := by
  rcases Int.gcd_dvd_right (a 0) (a 1) with ⟨q, hq⟩
  have hdiv : da a * q / da a = q :=
    Int.mul_ediv_cancel_left q (Int.ne_of_gt (one_le_da h))
  rw [alpha2_def, hq, ← da_def, hdiv]

/-- Factorization $b_0 = d_b \beta_1$ (in $0$-based indexing). -/
theorem b0_eq_db_mul_beta1 {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) : b 0 = db b * beta1 b := by
  rcases Int.gcd_dvd_left (b 0) (b 1) with ⟨q, hq⟩
  have hdiv : db b * q / db b = q :=
    Int.mul_ediv_cancel_left q (Int.ne_of_gt (one_le_db h))
  rw [beta1_def, hq, ← db_def, hdiv]

/-- Factorization $b_1 = d_b \beta_2$ (in $0$-based indexing). -/
theorem b1_eq_db_mul_beta2 {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) : b 1 = db b * beta2 b := by
  rcases Int.gcd_dvd_right (b 0) (b 1) with ⟨q, hq⟩
  have hdiv : db b * q / db b = q :=
    Int.mul_ediv_cancel_left q (Int.ne_of_gt (one_le_db h))
  rw [beta2_def, hq, ← db_def, hdiv]

/-- Positivity $1 \le \alpha_1$ for any four close factorizations. -/
theorem one_le_alpha1 {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) : 1 ≤ alpha1 a := by
  have hda : 0 < da a := one_le_da h
  have ha0 : 0 < da a * alpha1 a := by
    rw [← a0_eq_da_mul_alpha1 h]
    exact h.one_le_a 0
  exact pos_of_mul_pos_right ha0 hda.le

/-- Positivity $1 \le \alpha_2$ for any four close factorizations. -/
theorem one_le_alpha2 {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) : 1 ≤ alpha2 a := by
  have hda : 0 < da a := one_le_da h
  have ha1 : 0 < da a * alpha2 a := by
    rw [← a1_eq_da_mul_alpha2 h]
    exact h.one_le_a 1
  exact pos_of_mul_pos_right ha1 hda.le

/-- Positivity $1 \le \beta_1$ for any four close factorizations. -/
theorem one_le_beta1 {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) : 1 ≤ beta1 b := by
  have hdb : 0 < db b := one_le_db h
  have hb0 : 0 < db b * beta1 b := by
    rw [← b0_eq_db_mul_beta1 h]
    exact h.one_le_b 0
  exact pos_of_mul_pos_right hb0 hdb.le

/-- Positivity $1 \le \beta_2$ for any four close factorizations. -/
theorem one_le_beta2 {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) : 1 ≤ beta2 b := by
  have hdb : 0 < db b := one_le_db h
  have hb1 : 0 < db b * beta2 b := by
    rw [← b1_eq_db_mul_beta2 h]
    exact h.one_le_b 1
  exact pos_of_mul_pos_right hb1 hdb.le

/-- Coprimality of the reduced upper shifts $\alpha_1$ and $\alpha_2$. -/
theorem coprime_alpha {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) :
    Nat.Coprime (alpha1 a).natAbs (alpha2 a).natAbs :=
  coprime_div_gcd_of_pos (h.one_le_a 0)

/-- Coprimality of the reduced lower shifts $\beta_1$ and $\beta_2$. -/
theorem coprime_beta {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) :
    Nat.Coprime (beta1 b).natAbs (beta2 b).natAbs :=
  coprime_div_gcd_of_pos (h.one_le_b 0)

/-! ### Divisibility of D21 and Pell parameter identities -/

/-- Reduced determinant identity $D_{21} = d_a d_b (\alpha_2 \beta_1 - \beta_2 \alpha_1)$. -/
theorem D21_eq_da_mul_db_mul {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) :
    skew (k := 4) a b 1 0 = da a * db b * (alpha2 a * beta1 b - beta2 b * alpha1 a) := by
  rw [skew_def]
  conv_lhs =>
    rw [a1_eq_da_mul_alpha2 h, b0_eq_db_mul_beta1 h,
      a0_eq_da_mul_alpha1 h, b1_eq_db_mul_beta2 h]
  ring

/-- Divisibility $d_a d_b \mid D_{21}$ for any four close factorizations. -/
theorem da_mul_db_dvd_D21 {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) :
    da a * db b ∣ skew (k := 4) a b 1 0 :=
  ⟨alpha2 a * beta1 b - beta2 b * alpha1 a, D21_eq_da_mul_db_mul h⟩

private lemma skew32_mul_beta1_sub {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) :
    skew (k := 4) a b 2 1 * beta1 b * (a 2 - da a * alpha1 a) =
      skew (k := 4) a b 2 0 * beta2 b * (a 2 - da a * alpha2 a) := by
  have hB : 0 < B := h.one_le_B
  have hdb : 0 < db b := one_le_db h
  have hne : B * db b ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  calc
    B * db b * (skew (k := 4) a b 2 1 * beta1 b * (a 2 - da a * alpha1 a))
      = (skew (k := 4) a b 2 1 * B) * (db b * beta1 b) * (a 2 - da a * alpha1 a) := by ring
    _ = (b 2 * b 1 * (a 2 - a 1)) * b 0 * (a 2 - a 0) := by
          rw [skew_mul_B h 2 1, ← b0_eq_db_mul_beta1 h, ← a0_eq_da_mul_alpha1 h]
    _ = (b 2 * b 0 * (a 2 - a 0)) * b 1 * (a 2 - a 1) := by ring
    _ = (skew (k := 4) a b 2 0 * B) * (db b * beta2 b) * (a 2 - da a * alpha2 a) := by
          rw [← skew_mul_B h 2 0, b1_eq_db_mul_beta2 h, a1_eq_da_mul_alpha2 h]
    _ = B * db b * (skew (k := 4) a b 2 0 * beta2 b * (a 2 - da a * alpha2 a)) := by ring

private lemma skew32_mul_alpha1_sub {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) :
    skew (k := 4) a b 2 1 * alpha1 a * (b 2 - db b * beta1 b) =
      skew (k := 4) a b 2 0 * alpha2 a * (b 2 - db b * beta2 b) := by
  have hA : 0 < A := h.one_le_A
  have hda : 0 < da a := one_le_da h
  have hne : A * da a ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  calc
    A * da a * (skew (k := 4) a b 2 1 * alpha1 a * (b 2 - db b * beta1 b))
      = (skew (k := 4) a b 2 1 * A) * (da a * alpha1 a) * (b 2 - db b * beta1 b) := by ring
    _ = (a 2 * a 1 * (b 2 - b 1)) * a 0 * (b 2 - b 0) := by
          rw [skew_mul_A h 2 1, ← a0_eq_da_mul_alpha1 h, ← b0_eq_db_mul_beta1 h]
    _ = (a 2 * a 0 * (b 2 - b 0)) * a 1 * (b 2 - b 1) := by ring
    _ = (skew (k := 4) a b 2 0 * A) * (da a * alpha2 a) * (b 2 - db b * beta2 b) := by
          rw [← skew_mul_A h 2 0, a1_eq_da_mul_alpha2 h, b1_eq_db_mul_beta2 h]
    _ = A * da a * (skew (k := 4) a b 2 0 * alpha2 a * (b 2 - db b * beta2 b)) := by ring

/-- Defining product identity $\beta_1 k = D_{31} (a_2 - d_a \alpha_2)$ (in $0$-based indexing). -/
theorem beta1_mul_pellK {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) :
    beta1 b * pellK a b = skew (k := 4) a b 2 0 * (a 2 - da a * alpha2 a) := by
  have hdvd_mul : beta1 b ∣ skew (k := 4) a b 2 0 * (a 2 - da a * alpha2 a) * beta2 b :=
    ⟨skew (k := 4) a b 2 1 * (a 2 - da a * alpha1 a), by
      linear_combination -skew32_mul_beta1_sub h⟩
  have hcop : IsCoprime (beta1 b) (beta2 b) :=
    Int.isCoprime_iff_nat_coprime.mpr (coprime_beta h)
  have hdvd : beta1 b ∣ skew (k := 4) a b 2 0 * (a 2 - da a * alpha2 a) :=
    hcop.dvd_of_dvd_mul_right hdvd_mul
  rw [← a1_eq_da_mul_alpha2 h] at hdvd ⊢
  rw [pellK_def]
  exact Int.mul_ediv_cancel' hdvd

/-- Companion product identity $\beta_2 k = D_{32} (a_2 - d_a \alpha_1)$ (in $0$-based indexing). -/
theorem beta2_mul_pellK {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) :
    beta2 b * pellK a b = skew (k := 4) a b 2 1 * (a 2 - da a * alpha1 a) := by
  have hb1 : 0 < beta1 b := one_le_beta1 h
  apply mul_left_cancel₀ hb1.ne'
  calc
    beta1 b * (beta2 b * pellK a b)
      = beta2 b * (beta1 b * pellK a b) := by ring
    _ = beta2 b * (skew (k := 4) a b 2 0 * (a 2 - da a * alpha2 a)) := by
          rw [beta1_mul_pellK h]
    _ = skew (k := 4) a b 2 0 * beta2 b * (a 2 - da a * alpha2 a) := by ring
    _ = skew (k := 4) a b 2 1 * beta1 b * (a 2 - da a * alpha1 a) :=
          (skew32_mul_beta1_sub h).symm
    _ = beta1 b * (skew (k := 4) a b 2 1 * (a 2 - da a * alpha1 a)) := by ring

/-- Positivity $1 \le k$ for the first generalized Pell parameter. -/
theorem one_le_pellK {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) : 1 ≤ pellK a b := by
  have hb1 : 0 < beta1 b := one_le_beta1 h
  have h31 : 0 < skew (k := 4) a b 2 0 := skew_pos h (by decide : (0 : Fin 3) < 2)
  have ha12 : 0 < a 2 - a 1 := sub_pos.mpr (h.a_strictMono (by decide : (1 : Fin 3) < 2))
  have hmul : 0 < beta1 b * pellK a b := by
    rw [beta1_mul_pellK h, ← a1_eq_da_mul_alpha2 h]
    exact mul_pos h31 ha12
  exact pos_of_mul_pos_right hmul hb1.le

/-- Defining product identity $\alpha_1 m = D_{31} (b_2 - d_b \beta_2)$ (in $0$-based indexing). -/
theorem alpha1_mul_pellM {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) :
    alpha1 a * pellM a b = skew (k := 4) a b 2 0 * (b 2 - db b * beta2 b) := by
  have hdvd_mul : alpha1 a ∣ skew (k := 4) a b 2 0 * (b 2 - db b * beta2 b) * alpha2 a :=
    ⟨skew (k := 4) a b 2 1 * (b 2 - db b * beta1 b), by
      linear_combination -skew32_mul_alpha1_sub h⟩
  have hcop : IsCoprime (alpha1 a) (alpha2 a) :=
    Int.isCoprime_iff_nat_coprime.mpr (coprime_alpha h)
  have hdvd : alpha1 a ∣ skew (k := 4) a b 2 0 * (b 2 - db b * beta2 b) :=
    hcop.dvd_of_dvd_mul_right hdvd_mul
  rw [← b1_eq_db_mul_beta2 h] at hdvd ⊢
  rw [pellM_def]
  exact Int.mul_ediv_cancel' hdvd

/-- Companion product identity $\alpha_2 m = D_{32} (b_2 - d_b \beta_1)$ (in $0$-based indexing). -/
theorem alpha2_mul_pellM {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) :
    alpha2 a * pellM a b = skew (k := 4) a b 2 1 * (b 2 - db b * beta1 b) := by
  have ha1 : 0 < alpha1 a := one_le_alpha1 h
  apply mul_left_cancel₀ ha1.ne'
  calc
    alpha1 a * (alpha2 a * pellM a b)
      = alpha2 a * (alpha1 a * pellM a b) := by ring
    _ = alpha2 a * (skew (k := 4) a b 2 0 * (b 2 - db b * beta2 b)) := by
          rw [alpha1_mul_pellM h]
    _ = skew (k := 4) a b 2 0 * alpha2 a * (b 2 - db b * beta2 b) := by ring
    _ = skew (k := 4) a b 2 1 * alpha1 a * (b 2 - db b * beta1 b) :=
          (skew32_mul_alpha1_sub h).symm
    _ = alpha1 a * (skew (k := 4) a b 2 1 * (b 2 - db b * beta1 b)) := by ring

/-- Positivity $1 \le m$ for the second generalized Pell parameter. -/
theorem one_le_pellM {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) : 1 ≤ pellM a b := by
  have ha1 : 0 < alpha1 a := one_le_alpha1 h
  have h31 : 0 < skew (k := 4) a b 2 0 := skew_pos h (by decide : (0 : Fin 3) < 2)
  have hb12 : 0 < b 2 - b 1 := sub_pos.mpr (h.b_strictMono (by decide : (1 : Fin 3) < 2))
  have hmul : 0 < alpha1 a * pellM a b := by
    rw [alpha1_mul_pellM h, ← b1_eq_db_mul_beta2 h]
    exact mul_pos h31 hb12
  exact pos_of_mul_pos_right hmul ha1.le

/-- Strict inequality $m d_b < k d_a$ between the generalized Pell parameters. -/
theorem pellM_mul_db_lt_pellK_mul_da {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) :
    pellM a b * db b < pellK a b * da a := by
  have ha1 : 0 < alpha1 a := one_le_alpha1 h
  have hb1 : 0 < beta1 b := one_le_beta1 h
  have h31 : 0 < skew (k := 4) a b 2 0 := skew_pos h (by decide : (0 : Fin 3) < 2)
  have hb0 : 0 < b 0 := h.one_le_b 0
  have hdb12 : 0 < b 2 - b 1 := sub_pos.mpr (h.b_strictMono (by decide : (1 : Fin 3) < 2))
  have hlt0 : b 0 < a 0 := lem1_lt h 0
  have hlt_sub : b 2 - b 1 < a 2 - a 1 := lem1_sub h (by decide : (1 : Fin 3) < 2)
  have hprod : (b 2 - b 1) * b 0 < (a 2 - a 1) * a 0 :=
    mul_lt_mul'' hlt_sub hlt0 hdb12.le hb0.le
  have hmul :
      (alpha1 a * beta1 b) * (pellM a b * db b) <
        (alpha1 a * beta1 b) * (pellK a b * da a) := by
    calc
      (alpha1 a * beta1 b) * (pellM a b * db b)
        = (alpha1 a * pellM a b) * (db b * beta1 b) := by ring
      _ = skew (k := 4) a b 2 0 * (b 2 - b 1) * b 0 := by
          rw [alpha1_mul_pellM h, ← b1_eq_db_mul_beta2 h, ← b0_eq_db_mul_beta1 h]
      _ = skew (k := 4) a b 2 0 * ((b 2 - b 1) * b 0) := by ring
      _ < skew (k := 4) a b 2 0 * ((a 2 - a 1) * a 0) :=
          mul_lt_mul_of_pos_left hprod h31
      _ = (beta1 b * pellK a b) * (da a * alpha1 a) := by
          rw [beta1_mul_pellK h, ← a1_eq_da_mul_alpha2 h, ← a0_eq_da_mul_alpha1 h]
          ring
      _ = (alpha1 a * beta1 b) * (pellK a b * da a) := by ring
  exact lt_of_mul_lt_mul_left hmul (mul_pos ha1 hb1).le

/-- Product identity $D_{21} k m = d_a d_b D_{32} D_{31} (D_{32} + D_{21} - D_{31})$. -/
theorem D21_mul_pellK_mul_pellM {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) :
    skew (k := 4) a b 1 0 * pellK a b * pellM a b =
      da a * db b * skew (k := 4) a b 2 1 * skew (k := 4) a b 2 0 *
        (skew (k := 4) a b 2 1 + skew (k := 4) a b 1 0 - skew (k := 4) a b 2 0) := by
  have hb2 : 0 < beta2 b := one_le_beta2 h
  have ha1 : 0 < alpha1 a := one_le_alpha1 h
  have hne : beta2 b * alpha1 a ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  calc
    beta2 b * alpha1 a * (skew (k := 4) a b 1 0 * pellK a b * pellM a b)
      = skew (k := 4) a b 1 0 * (beta2 b * pellK a b) * (alpha1 a * pellM a b) := by ring
    _ = skew (k := 4) a b 1 0 * (skew (k := 4) a b 2 1 * (a 2 - a 0)) *
          (skew (k := 4) a b 2 0 * (b 2 - b 1)) := by
          rw [beta2_mul_pellK h, alpha1_mul_pellM h, ← a0_eq_da_mul_alpha1 h,
            ← b1_eq_db_mul_beta2 h]
    _ = skew (k := 4) a b 2 1 * skew (k := 4) a b 2 0 *
          (skew (k := 4) a b 1 0 * (b 2 - b 1) * (a 2 - a 0)) := by ring
    _ = skew (k := 4) a b 2 1 * skew (k := 4) a b 2 0 *
          (b 1 * a 0 *
            (skew (k := 4) a b 2 1 + skew (k := 4) a b 1 0 - skew (k := 4) a b 2 0)) := by
          rw [← skew_add_sub_skew_eq h]
    _ = beta2 b * alpha1 a *
          (da a * db b * skew (k := 4) a b 2 1 * skew (k := 4) a b 2 0 *
            (skew (k := 4) a b 2 1 + skew (k := 4) a b 1 0 - skew (k := 4) a b 2 0)) := by
          rw [b1_eq_db_mul_beta2 h, a0_eq_da_mul_alpha1 h]
          ring

/-! ### Linear shift formulas and the generalized Pell equation -/

/-- Linear identity $D_{21} a_2 = d_a (D_{31} \alpha_2 - D_{32} \alpha_1)$ (in $0$-based
indexing). -/
theorem D21_mul_a2_eq {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) :
    skew (k := 4) a b 1 0 * a 2 =
      da a * (skew (k := 4) a b 2 0 * alpha2 a - skew (k := 4) a b 2 1 * alpha1 a) := by
  have h3 := (lem3 a b).1
  have ha1 : a 1 = da a * alpha2 a := a1_eq_da_mul_alpha2 h
  have ha0 : a 0 = da a * alpha1 a := a0_eq_da_mul_alpha1 h
  linear_combination -h3 + skew (k := 4) a b 2 0 * ha1 - skew (k := 4) a b 2 1 * ha0

/-- Linear identity $D_{21} b_2 = d_b (D_{31} \beta_2 - D_{32} \beta_1)$ (in $0$-based
indexing). -/
theorem D21_mul_b2_eq {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) :
    skew (k := 4) a b 1 0 * b 2 =
      db b * (skew (k := 4) a b 2 0 * beta2 b - skew (k := 4) a b 2 1 * beta1 b) := by
  have h3 := (lem3 a b).2
  have hb1 : b 1 = db b * beta2 b := b1_eq_db_mul_beta2 h
  have hb0 : b 0 = db b * beta1 b := b0_eq_db_mul_beta1 h
  linear_combination -h3 + skew (k := 4) a b 2 0 * hb1 - skew (k := 4) a b 2 1 * hb0

/-- Linear expression for $\alpha_2$ in terms of $k \beta_1$ and $\alpha_1$. -/
theorem alpha2_pell_eq {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) :
    da a * skew (k := 4) a b 2 0 * (skew (k := 4) a b 2 0 - skew (k := 4) a b 1 0) * alpha2 a =
      skew (k := 4) a b 1 0 * pellK a b * beta1 b +
        da a * skew (k := 4) a b 2 0 * skew (k := 4) a b 2 1 * alpha1 a := by
  have hk := beta1_mul_pellK h
  have ha2 := D21_mul_a2_eq h
  linear_combination -skew (k := 4) a b 2 0 * ha2 - skew (k := 4) a b 1 0 * hk

/-- Linear expression for $\beta_2$ in terms of $m \alpha_1$ and $\beta_1$. -/
theorem beta2_pell_eq {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) :
    db b * skew (k := 4) a b 2 0 * (skew (k := 4) a b 2 0 - skew (k := 4) a b 1 0) * beta2 b =
      skew (k := 4) a b 1 0 * pellM a b * alpha1 a +
        db b * skew (k := 4) a b 2 0 * skew (k := 4) a b 2 1 * beta1 b := by
  have hm := alpha1_mul_pellM h
  have hb2 := D21_mul_b2_eq h
  linear_combination -skew (k := 4) a b 2 0 * hb2 - skew (k := 4) a b 1 0 * hm

/-- Linear identity $a_2 (D_{31} - D_{21}) = k \beta_1 + d_a D_{32} \alpha_1$ (in $0$-based
indexing). -/
theorem a2_mul_D31_sub_D21 {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) :
    a 2 * (skew (k := 4) a b 2 0 - skew (k := 4) a b 1 0) =
      pellK a b * beta1 b + da a * skew (k := 4) a b 2 1 * alpha1 a := by
  have hk := beta1_mul_pellK h
  have h3 := (lem3 a b).1
  have ha1 : a 1 = da a * alpha2 a := a1_eq_da_mul_alpha2 h
  have ha0 : a 0 = da a * alpha1 a := a0_eq_da_mul_alpha1 h
  linear_combination -hk + h3 - skew (k := 4) a b 2 0 * ha1 + skew (k := 4) a b 2 1 * ha0

/-- Generalized Pell equation
$d_b k \beta_1^2 - d_a m \alpha_1^2 = D_{31} (D_{31} - D_{21})$ for four close factorizations. -/
theorem pell_eq {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) :
    db b * pellK a b * beta1 b ^ 2 - da a * pellM a b * alpha1 a ^ 2 =
      skew (k := 4) a b 2 0 * (skew (k := 4) a b 2 0 - skew (k := 4) a b 1 0) := by
  have h21 : skew (k := 4) a b 1 0 ≠ 0 :=
    (skew_pos h (by decide : (0 : Fin 3) < 1)).ne'
  have hD21 := D21_eq_da_mul_db_mul h
  have ha2 := alpha2_pell_eq h
  have hb2 := beta2_pell_eq h
  apply mul_left_cancel₀ h21
  linear_combination
    -skew (k := 4) a b 2 0 * (skew (k := 4) a b 2 0 - skew (k := 4) a b 1 0) * hD21 -
    db b * beta1 b * ha2 + da a * alpha1 a * hb2

/-- Reduction $d_a = 1$ when $D_{21} = 1$. -/
theorem da_eq_one_of_D21_eq_one {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C)
    (h21 : skew (k := 4) a b 1 0 = 1) : da a = 1 := by
  have hdvd : da a * db b ∣ 1 := h21 ▸ da_mul_db_dvd_D21 h
  have hda_pos : 1 ≤ da a := one_le_da h
  have hdb_pos : 1 ≤ db b := one_le_db h
  have hmul_le : da a * db b ≤ 1 := Int.le_of_dvd Int.zero_lt_one hdvd
  nlinarith

/-- Reduction $d_b = 1$ when $D_{21} = 1$. -/
theorem db_eq_one_of_D21_eq_one {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C)
    (h21 : skew (k := 4) a b 1 0 = 1) : db b = 1 := by
  have hdvd : da a * db b ∣ 1 := h21 ▸ da_mul_db_dvd_D21 h
  have hda_pos : 1 ≤ da a := one_le_da h
  have hdb_pos : 1 ≤ db b := one_le_db h
  have hmul_le : da a * db b ≤ 1 := Int.le_of_dvd Int.zero_lt_one hdvd
  nlinarith

/-- Strict inequality $m < k$ between the Pell parameters when $D_{21} = 1$. -/
theorem pellM_lt_pellK_of_D21_eq_one {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C)
    (h21 : skew (k := 4) a b 1 0 = 1) : pellM a b < pellK a b := by
  have hineq := pellM_mul_db_lt_pellK_mul_da h
  rw [da_eq_one_of_D21_eq_one h h21, db_eq_one_of_D21_eq_one h h21, mul_one, mul_one] at hineq
  exact hineq

/-- Specialization of the Pell equation and parameter product identity when $D_{21} = 1$. -/
theorem pell_eq_of_D21_eq_one {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C)
    (h21 : skew (k := 4) a b 1 0 = 1) :
    pellK a b * b 0 ^ 2 - pellM a b * a 0 ^ 2 =
      skew (k := 4) a b 2 0 * (skew (k := 4) a b 2 0 - 1) ∧
    pellK a b * pellM a b =
      skew (k := 4) a b 2 1 * skew (k := 4) a b 2 0 *
        (skew (k := 4) a b 2 1 - skew (k := 4) a b 2 0 + 1) := by
  have hda : da a = 1 := da_eq_one_of_D21_eq_one h h21
  have hdb : db b = 1 := db_eq_one_of_D21_eq_one h h21
  have ha1 : alpha1 a = a 0 := by
    have h0 := a0_eq_da_mul_alpha1 h
    rw [hda, one_mul] at h0
    exact h0.symm
  have hb1 : beta1 b = b 0 := by
    have h0 := b0_eq_db_mul_beta1 h
    rw [hdb, one_mul] at h0
    exact h0.symm
  constructor
  · have hp := pell_eq h
    rw [h21, hda, hdb, ha1, hb1] at hp
    linear_combination hp
  · have hkm := D21_mul_pellK_mul_pellM h
    rw [h21, hda, hdb] at hkm
    linear_combination hkm

/-! ### Exact closeness ratio formulas in Pell parameters -/

/-- Intermediate exact formula expressing `ratioFour A a` in terms of $\alpha_1, \alpha_2, \beta_1,
\beta_2, d_a, d_b, k$, and the skews. -/
theorem ratioFour_temp_pell {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) :
    ratioFour A a =
      (((skew (k := 4) a b 2 0 : ℝ) - (skew (k := 4) a b 1 0 : ℝ)) ^ 3 *
        (da a : ℝ) ^ 2 * (db b : ℝ) * (alpha2 a : ℝ) * (alpha1 a : ℝ) *
        ((beta2 b : ℝ) - (beta1 b : ℝ))) /
      ((skew (k := 4) a b 1 0 : ℝ) *
        ((pellK a b : ℝ) * (beta1 b : ℝ) +
          (da a : ℝ) * (skew (k := 4) a b 2 1 : ℝ) * (alpha1 a : ℝ)) ^ 3) := by
  have ha2_pos : (0 : ℝ) < a 2 := Int.cast_pos.mpr (h.one_le_a 2)
  have h21_pos : (0 : ℝ) < skew (k := 4) a b 1 0 :=
    Int.cast_pos.mpr (skew_pos h (by decide : (0 : Fin 3) < 1))
  have hdiff_pos : (0 : ℝ) < (skew (k := 4) a b 2 0 : ℝ) - (skew (k := 4) a b 1 0 : ℝ) := by
    exact_mod_cast sub_pos.mpr (lem4 h)
  have ha2_mul :
      (a 2 : ℝ) * ((skew (k := 4) a b 2 0 : ℝ) - (skew (k := 4) a b 1 0 : ℝ)) =
        (pellK a b : ℝ) * (beta1 b : ℝ) +
          (da a : ℝ) * (skew (k := 4) a b 2 1 : ℝ) * (alpha1 a : ℝ) := by
    exact_mod_cast a2_mul_D31_sub_D21 h
  have hden_pos :
      0 < (pellK a b : ℝ) * (beta1 b : ℝ) +
        (da a : ℝ) * (skew (k := 4) a b 2 1 : ℝ) * (alpha1 a : ℝ) := by
    rw [← ha2_mul]
    exact mul_pos ha2_pos hdiff_pos
  have hA_eq :
      (skew (k := 4) a b 1 0 : ℝ) * (A : ℝ) =
        (da a : ℝ) ^ 2 * (db b : ℝ) * (alpha2 a : ℝ) * (alpha1 a : ℝ) *
          ((beta2 b : ℝ) - (beta1 b : ℝ)) := by
    have hA_int :
        skew (k := 4) a b 1 0 * A =
          da a ^ 2 * db b * alpha2 a * alpha1 a * (beta2 b - beta1 b) := by
      have hskew := skew_mul_A h 1 0
      rw [a1_eq_da_mul_alpha2 h, a0_eq_da_mul_alpha1 h,
        b1_eq_db_mul_beta2 h, b0_eq_db_mul_beta1 h] at hskew
      linear_combination hskew
    exact_mod_cast hA_int
  rw [ratioFour_def]
  have hne :
      (a 2 : ℝ) ^ 3 * ((skew (k := 4) a b 1 0 : ℝ) *
        ((pellK a b : ℝ) * (beta1 b : ℝ) +
          (da a : ℝ) * (skew (k := 4) a b 2 1 : ℝ) * (alpha1 a : ℝ)) ^ 3) ≠ 0 := by
    positivity
  rw [div_eq_div_iff (pow_pos ha2_pos 3).ne'
    (mul_pos h21_pos (pow_pos hden_pos 3)).ne']
  calc
    (A : ℝ) * ((skew (k := 4) a b 1 0 : ℝ) *
        ((pellK a b : ℝ) * (beta1 b : ℝ) +
          (da a : ℝ) * (skew (k := 4) a b 2 1 : ℝ) * (alpha1 a : ℝ)) ^ 3)
      = ((skew (k := 4) a b 1 0 : ℝ) * (A : ℝ)) *
          ((a 2 : ℝ) * ((skew (k := 4) a b 2 0 : ℝ) - (skew (k := 4) a b 1 0 : ℝ))) ^ 3 := by
          rw [ha2_mul]
          ring
    _ = ((da a : ℝ) ^ 2 * (db b : ℝ) * (alpha2 a : ℝ) * (alpha1 a : ℝ) *
          ((beta2 b : ℝ) - (beta1 b : ℝ))) *
          ((a 2 : ℝ) ^ 3 *
            ((skew (k := 4) a b 2 0 : ℝ) - (skew (k := 4) a b 1 0 : ℝ)) ^ 3) := by
          rw [hA_eq]
          ring
    _ = (((skew (k := 4) a b 2 0 : ℝ) - (skew (k := 4) a b 1 0 : ℝ)) ^ 3 *
          (da a : ℝ) ^ 2 * (db b : ℝ) * (alpha2 a : ℝ) * (alpha1 a : ℝ) *
          ((beta2 b : ℝ) - (beta1 b : ℝ))) * (a 2 : ℝ) ^ 3 := by ring

/-- Exact formula expressing `ratioFour A a` solely in terms of $\alpha_1, \beta_1, d_a, d_b, k, m$,
and the skews $D_{21}, D_{31}, D_{32}$. -/
theorem ratioFour_exact_pell {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C) :
    ratioFour A a =
      (((skew (k := 4) a b 2 0 : ℝ) - (skew (k := 4) a b 1 0 : ℝ)) * (da a : ℝ) *
        ((skew (k := 4) a b 1 0 : ℝ) * (pellK a b : ℝ) *
          ((beta1 b : ℝ) / (alpha1 a : ℝ)) +
          (da a : ℝ) * (skew (k := 4) a b 2 0 : ℝ) * (skew (k := 4) a b 2 1 : ℝ)) *
        ((skew (k := 4) a b 1 0 : ℝ) * (pellM a b : ℝ) +
          (db b : ℝ) * (skew (k := 4) a b 2 0 : ℝ) *
            ((skew (k := 4) a b 2 1 : ℝ) + (skew (k := 4) a b 1 0 : ℝ) -
              (skew (k := 4) a b 2 0 : ℝ)) *
            ((beta1 b : ℝ) / (alpha1 a : ℝ)))) /
      ((skew (k := 4) a b 1 0 : ℝ) * (skew (k := 4) a b 2 0 : ℝ) ^ 2 *
        ((pellK a b : ℝ) * ((beta1 b : ℝ) / (alpha1 a : ℝ)) +
          (da a : ℝ) * (skew (k := 4) a b 2 1 : ℝ)) ^ 3) := by
  have ha1_pos : (0 : ℝ) < alpha1 a := Int.cast_pos.mpr (one_le_alpha1 h)
  have hb1_pos : (0 : ℝ) < beta1 b := Int.cast_pos.mpr (one_le_beta1 h)
  have hda_pos : (0 : ℝ) < da a := Int.cast_pos.mpr (one_le_da h)
  have hdb_pos : (0 : ℝ) < db b := Int.cast_pos.mpr (one_le_db h)
  have hk_pos : (0 : ℝ) < pellK a b := Int.cast_pos.mpr (one_le_pellK h)
  have h21_pos : (0 : ℝ) < skew (k := 4) a b 1 0 :=
    Int.cast_pos.mpr (skew_pos h (by decide : (0 : Fin 3) < 1))
  have h31_pos : (0 : ℝ) < skew (k := 4) a b 2 0 :=
    Int.cast_pos.mpr (skew_pos h (by decide : (0 : Fin 3) < 2))
  have h32_pos : (0 : ℝ) < skew (k := 4) a b 2 1 :=
    Int.cast_pos.mpr (skew_pos h (by decide : (1 : Fin 3) < 2))
  have hdiff_pos : (0 : ℝ) < (skew (k := 4) a b 2 0 : ℝ) - (skew (k := 4) a b 1 0 : ℝ) := by
    exact_mod_cast sub_pos.mpr (lem4 h)
  have ha2_eq :
      (da a : ℝ) * (skew (k := 4) a b 2 0 : ℝ) *
          ((skew (k := 4) a b 2 0 : ℝ) - (skew (k := 4) a b 1 0 : ℝ)) * (alpha2 a : ℝ) =
        (skew (k := 4) a b 1 0 : ℝ) * (pellK a b : ℝ) * (beta1 b : ℝ) +
          (da a : ℝ) * (skew (k := 4) a b 2 0 : ℝ) * (skew (k := 4) a b 2 1 : ℝ) *
            (alpha1 a : ℝ) := by
    exact_mod_cast alpha2_pell_eq h
  have hb2_sub_eq :
      (db b : ℝ) * (skew (k := 4) a b 2 0 : ℝ) *
          ((skew (k := 4) a b 2 0 : ℝ) - (skew (k := 4) a b 1 0 : ℝ)) *
          ((beta2 b : ℝ) - (beta1 b : ℝ)) =
        (skew (k := 4) a b 1 0 : ℝ) * (pellM a b : ℝ) * (alpha1 a : ℝ) +
          (db b : ℝ) * (skew (k := 4) a b 2 0 : ℝ) *
            ((skew (k := 4) a b 2 1 : ℝ) + (skew (k := 4) a b 1 0 : ℝ) -
              (skew (k := 4) a b 2 0 : ℝ)) * (beta1 b : ℝ) := by
    have hb2_int :
        db b * skew (k := 4) a b 2 0 * (skew (k := 4) a b 2 0 - skew (k := 4) a b 1 0) *
            (beta2 b - beta1 b) =
          skew (k := 4) a b 1 0 * pellM a b * alpha1 a +
            db b * skew (k := 4) a b 2 0 *
              (skew (k := 4) a b 2 1 + skew (k := 4) a b 1 0 - skew (k := 4) a b 2 0) *
              beta1 b := by
      have hb2 := beta2_pell_eq h
      linear_combination hb2
    exact_mod_cast hb2_int
  have hr1 :
      (skew (k := 4) a b 1 0 : ℝ) * (pellK a b : ℝ) * ((beta1 b : ℝ) / (alpha1 a : ℝ)) +
          (da a : ℝ) * (skew (k := 4) a b 2 0 : ℝ) * (skew (k := 4) a b 2 1 : ℝ) =
        ((da a : ℝ) * (skew (k := 4) a b 2 0 : ℝ) *
          ((skew (k := 4) a b 2 0 : ℝ) - (skew (k := 4) a b 1 0 : ℝ)) * (alpha2 a : ℝ)) /
        (alpha1 a : ℝ) := by
    rw [eq_div_iff ha1_pos.ne']
    calc
      ((skew (k := 4) a b 1 0 : ℝ) * (pellK a b : ℝ) * ((beta1 b : ℝ) / (alpha1 a : ℝ)) +
          (da a : ℝ) * (skew (k := 4) a b 2 0 : ℝ) * (skew (k := 4) a b 2 1 : ℝ)) *
          (alpha1 a : ℝ)
        = (skew (k := 4) a b 1 0 : ℝ) * (pellK a b : ℝ) *
            ((beta1 b : ℝ) / (alpha1 a : ℝ) * (alpha1 a : ℝ)) +
            (da a : ℝ) * (skew (k := 4) a b 2 0 : ℝ) * (skew (k := 4) a b 2 1 : ℝ) *
              (alpha1 a : ℝ) := by ring
      _ = (skew (k := 4) a b 1 0 : ℝ) * (pellK a b : ℝ) * (beta1 b : ℝ) +
            (da a : ℝ) * (skew (k := 4) a b 2 0 : ℝ) * (skew (k := 4) a b 2 1 : ℝ) *
              (alpha1 a : ℝ) := by rw [div_mul_cancel₀ _ ha1_pos.ne']
      _ = (da a : ℝ) * (skew (k := 4) a b 2 0 : ℝ) *
            ((skew (k := 4) a b 2 0 : ℝ) - (skew (k := 4) a b 1 0 : ℝ)) *
            (alpha2 a : ℝ) := ha2_eq.symm
  have hr2 :
      (skew (k := 4) a b 1 0 : ℝ) * (pellM a b : ℝ) +
          (db b : ℝ) * (skew (k := 4) a b 2 0 : ℝ) *
            ((skew (k := 4) a b 2 1 : ℝ) + (skew (k := 4) a b 1 0 : ℝ) -
              (skew (k := 4) a b 2 0 : ℝ)) *
            ((beta1 b : ℝ) / (alpha1 a : ℝ)) =
        ((db b : ℝ) * (skew (k := 4) a b 2 0 : ℝ) *
          ((skew (k := 4) a b 2 0 : ℝ) - (skew (k := 4) a b 1 0 : ℝ)) *
          ((beta2 b : ℝ) - (beta1 b : ℝ))) /
        (alpha1 a : ℝ) := by
    rw [eq_div_iff ha1_pos.ne']
    calc
      ((skew (k := 4) a b 1 0 : ℝ) * (pellM a b : ℝ) +
          (db b : ℝ) * (skew (k := 4) a b 2 0 : ℝ) *
            ((skew (k := 4) a b 2 1 : ℝ) + (skew (k := 4) a b 1 0 : ℝ) -
              (skew (k := 4) a b 2 0 : ℝ)) *
            ((beta1 b : ℝ) / (alpha1 a : ℝ))) * (alpha1 a : ℝ)
        = (skew (k := 4) a b 1 0 : ℝ) * (pellM a b : ℝ) * (alpha1 a : ℝ) +
            (db b : ℝ) * (skew (k := 4) a b 2 0 : ℝ) *
              ((skew (k := 4) a b 2 1 : ℝ) + (skew (k := 4) a b 1 0 : ℝ) -
                (skew (k := 4) a b 2 0 : ℝ)) *
              ((beta1 b : ℝ) / (alpha1 a : ℝ) * (alpha1 a : ℝ)) := by ring
      _ = (skew (k := 4) a b 1 0 : ℝ) * (pellM a b : ℝ) * (alpha1 a : ℝ) +
            (db b : ℝ) * (skew (k := 4) a b 2 0 : ℝ) *
              ((skew (k := 4) a b 2 1 : ℝ) + (skew (k := 4) a b 1 0 : ℝ) -
                (skew (k := 4) a b 2 0 : ℝ)) * (beta1 b : ℝ) := by
            rw [div_mul_cancel₀ _ ha1_pos.ne']
      _ = (db b : ℝ) * (skew (k := 4) a b 2 0 : ℝ) *
            ((skew (k := 4) a b 2 0 : ℝ) - (skew (k := 4) a b 1 0 : ℝ)) *
            ((beta2 b : ℝ) - (beta1 b : ℝ)) := hb2_sub_eq.symm
  have hr3 :
      (pellK a b : ℝ) * ((beta1 b : ℝ) / (alpha1 a : ℝ)) +
          (da a : ℝ) * (skew (k := 4) a b 2 1 : ℝ) =
        ((pellK a b : ℝ) * (beta1 b : ℝ) +
          (da a : ℝ) * (skew (k := 4) a b 2 1 : ℝ) * (alpha1 a : ℝ)) /
        (alpha1 a : ℝ) := by
    rw [eq_div_iff ha1_pos.ne']
    calc
      ((pellK a b : ℝ) * ((beta1 b : ℝ) / (alpha1 a : ℝ)) +
          (da a : ℝ) * (skew (k := 4) a b 2 1 : ℝ)) * (alpha1 a : ℝ)
        = (pellK a b : ℝ) * ((beta1 b : ℝ) / (alpha1 a : ℝ) * (alpha1 a : ℝ)) +
            (da a : ℝ) * (skew (k := 4) a b 2 1 : ℝ) * (alpha1 a : ℝ) := by ring
      _ = (pellK a b : ℝ) * (beta1 b : ℝ) +
            (da a : ℝ) * (skew (k := 4) a b 2 1 : ℝ) * (alpha1 a : ℝ) := by
          rw [div_mul_cancel₀ _ ha1_pos.ne']
  rw [ratioFour_temp_pell h, hr1, hr2, hr3]
  field_simp

/-! ### Growth bounds when all skews are at most 5 -/

/-- Upper bound $a_2 \le 1148 \alpha_1$ (in $0$-based indexing) whenever
$D_{21}, D_{31}, D_{32} \le 5$. -/
theorem a2_le_of_skew_le_five {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C)
    (h21 : skew (k := 4) a b 1 0 ≤ 5)
    (h31 : skew (k := 4) a b 2 0 ≤ 5)
    (h32 : skew (k := 4) a b 2 1 ≤ 5) :
    a 2 ≤ 1148 * alpha1 a := by
  have h21_pos : 0 < skew (k := 4) a b 1 0 := skew_pos h (by decide : (0 : Fin 3) < 1)
  have h31_pos : 0 < skew (k := 4) a b 2 0 := skew_pos h (by decide : (0 : Fin 3) < 2)
  have h32_pos : 0 < skew (k := 4) a b 2 1 := skew_pos h (by decide : (1 : Fin 3) < 2)
  have hda_pos : 1 ≤ da a := one_le_da h
  have hdb_pos : 1 ≤ db b := one_le_db h
  have ha1_pos : 1 ≤ alpha1 a := one_le_alpha1 h
  have hb1_pos : 1 ≤ beta1 b := one_le_beta1 h
  have hk_pos : 1 ≤ pellK a b := one_le_pellK h
  have hm_pos : 1 ≤ pellM a b := one_le_pellM h
  have hdadb_le : da a * db b ≤ 5 := by
    have hmul_le : da a * db b ≤ skew (k := 4) a b 1 0 :=
      Int.le_of_dvd h21_pos (da_mul_db_dvd_D21 h)
    omega
  have hda_le : da a ≤ 5 := by nlinarith
  have hdb_le : db b ≤ 5 := by nlinarith
  have h4 : skew (k := 4) a b 1 0 < skew (k := 4) a b 2 0 := lem4 h
  have h5 : skew (k := 4) a b 2 0 < skew (k := 4) a b 2 1 + skew (k := 4) a b 1 0 := lem5 h
  have hkm_le : pellK a b * pellM a b ≤ 500 := by
    have hkm := D21_mul_pellK_mul_pellM h
    have htri : skew (k := 4) a b 2 1 + skew (k := 4) a b 1 0 - skew (k := 4) a b 2 0 ≤ 4 := by
      omega
    have htri_pos :
        0 < skew (k := 4) a b 2 1 + skew (k := 4) a b 1 0 - skew (k := 4) a b 2 0 := by
      omega
    have h12 : da a * db b * skew (k := 4) a b 2 1 ≤ 25 :=
      mul_le_mul hdadb_le h32 h32_pos.le (by omega)
    have h123 : da a * db b * skew (k := 4) a b 2 1 * skew (k := 4) a b 2 0 ≤ 125 :=
      mul_le_mul h12 h31 h31_pos.le (by omega)
    have hrhs :
        da a * db b * skew (k := 4) a b 2 1 * skew (k := 4) a b 2 0 *
          (skew (k := 4) a b 2 1 + skew (k := 4) a b 1 0 - skew (k := 4) a b 2 0) ≤ 500 :=
      mul_le_mul h123 htri htri_pos.le (by omega)
    have hlhs : pellK a b * pellM a b ≤ skew (k := 4) a b 1 0 * pellK a b * pellM a b := by
      calc
        pellK a b * pellM a b
          = 1 * (pellK a b * pellM a b) := (one_mul _).symm
        _ ≤ skew (k := 4) a b 1 0 * (pellK a b * pellM a b) :=
            mul_le_mul_of_nonneg_right h21_pos (by positivity)
        _ = skew (k := 4) a b 1 0 * pellK a b * pellM a b := by ring
    omega
  have hk_le : pellK a b ≤ 500 := by nlinarith
  have hm_le : pellM a b ≤ 500 := by nlinarith
  have hkb1_sq : (pellK a b * beta1 b) ^ 2 < (1123 * alpha1 a) ^ 2 := by
    have hp := pell_eq h
    have hstep1 :
        pellK a b * beta1 b ^ 2 ≤
          da a * pellM a b * alpha1 a ^ 2 +
            skew (k := 4) a b 2 0 * (skew (k := 4) a b 2 0 - skew (k := 4) a b 1 0) := by
      have hle : pellK a b * beta1 b ^ 2 ≤ db b * pellK a b * beta1 b ^ 2 := by
        have hsq : 0 ≤ pellK a b * beta1 b ^ 2 := by positivity
        calc
          pellK a b * beta1 b ^ 2
            = 1 * (pellK a b * beta1 b ^ 2) := (one_mul _).symm
          _ ≤ db b * (pellK a b * beta1 b ^ 2) :=
              mul_le_mul_of_nonneg_right hdb_pos hsq
          _ = db b * pellK a b * beta1 b ^ 2 := by ring
      omega
    have hstep2 :
        (pellK a b * beta1 b) ^ 2 ≤
          pellK a b * da a * pellM a b * alpha1 a ^ 2 +
            pellK a b * skew (k := 4) a b 2 0 *
              (skew (k := 4) a b 2 0 - skew (k := 4) a b 1 0) := by
      have hmul := mul_le_mul_of_nonneg_left hstep1 (by omega : 0 ≤ pellK a b)
      linarith only [hmul]
    have hterm1 : pellK a b * da a * pellM a b ≤ 1250000 := by
      have hkda : pellK a b * da a ≤ 2500 :=
        mul_le_mul hk_le hda_le (by omega) (by omega)
      exact mul_le_mul hkda hm_le (by omega) (by omega)
    have hterm2 :
        pellK a b * skew (k := 4) a b 2 0 *
          (skew (k := 4) a b 2 0 - skew (k := 4) a b 1 0) ≤ 10000 := by
      have hdiff_le : skew (k := 4) a b 2 0 - skew (k := 4) a b 1 0 ≤ 4 := by omega
      have hdiff_pos : 0 < skew (k := 4) a b 2 0 - skew (k := 4) a b 1 0 := by omega
      have hk31 : pellK a b * skew (k := 4) a b 2 0 ≤ 2500 :=
        mul_le_mul hk_le h31 h31_pos.le (by omega)
      exact mul_le_mul hk31 hdiff_le hdiff_pos.le (by omega)
    have ha1_sq : 1 ≤ alpha1 a ^ 2 := by nlinarith
    have hcomb : (pellK a b * beta1 b) ^ 2 ≤ 1260000 * alpha1 a ^ 2 := by
      have h1 : pellK a b * da a * pellM a b * alpha1 a ^ 2 ≤ 1250000 * alpha1 a ^ 2 :=
        mul_le_mul_of_nonneg_right hterm1 (by positivity)
      have h2 :
          pellK a b * skew (k := 4) a b 2 0 *
              (skew (k := 4) a b 2 0 - skew (k := 4) a b 1 0) ≤
            10000 * alpha1 a ^ 2 := by
        calc
          pellK a b * skew (k := 4) a b 2 0 *
              (skew (k := 4) a b 2 0 - skew (k := 4) a b 1 0)
            ≤ 10000 := hterm2
          _ = 10000 * 1 := by ring
          _ ≤ 10000 * alpha1 a ^ 2 :=
              mul_le_mul_of_nonneg_left ha1_sq (by omega)
      linarith only [hstep2, h1, h2]
    have hstrict : 1260000 * alpha1 a ^ 2 < (1123 * alpha1 a) ^ 2 := by
      have hpos : 0 < alpha1 a ^ 2 := by positivity
      linarith only [hpos]
    exact lt_of_le_of_lt hcomb hstrict
  have hkb1_le : pellK a b * beta1 b ≤ 1123 * alpha1 a := by
    by_contra hnot
    have hge : 1123 * alpha1 a + 1 ≤ pellK a b * beta1 b := by omega
    have hsq_ge : (1123 * alpha1 a) ^ 2 < (pellK a b * beta1 b) ^ 2 := by nlinarith
    omega
  have ha2_pos : 0 < a 2 := h.one_le_a 2
  have ha2_le_mul : a 2 ≤ a 2 * (skew (k := 4) a b 2 0 - skew (k := 4) a b 1 0) := by
    calc
      a 2 = a 2 * 1 := (mul_one _).symm
      _ ≤ a 2 * (skew (k := 4) a b 2 0 - skew (k := 4) a b 1 0) :=
          mul_le_mul_of_nonneg_left (by omega) ha2_pos.le
  have ha2_eq := a2_mul_D31_sub_D21 h
  have hda32 : da a * skew (k := 4) a b 2 1 ≤ 25 :=
    mul_le_mul hda_le h32 h32_pos.le (by omega)
  have hda32_le : da a * skew (k := 4) a b 2 1 * alpha1 a ≤ 25 * alpha1 a :=
    mul_le_mul_of_nonneg_right hda32 (by omega)
  omega

/-- Strict upper bound $(n : \mathbb{R}) < (1148 (\alpha_1 : \mathbb{R}))^6$ whenever
$D_{21}, D_{31}, D_{32} \le 5$. -/
theorem n_lt_of_skew_le_five {n A B : ℤ} {a b : Fin 3 → ℤ} {C : ℝ}
    (h : CloseFactorizations 4 n A B a b C)
    (h21 : skew (k := 4) a b 1 0 ≤ 5)
    (h31 : skew (k := 4) a b 2 0 ≤ 5)
    (h32 : skew (k := 4) a b 2 1 ≤ 5) :
    (n : ℝ) < (1148 * (alpha1 a : ℝ)) ^ 6 := by
  have ha2_pos : 0 < a 2 := h.one_le_a 2
  have ha0_pos : 0 < a 0 := h.one_le_a 0
  have ha1_pos : 0 < a 1 := h.one_le_a 1
  have ha02 : a 0 < a 2 := h.a_strictMono (by decide : (0 : Fin 3) < 2)
  have ha12 : a 1 < a 2 := h.a_strictMono (by decide : (1 : Fin 3) < 2)
  have hdb01 : 0 < b 1 - b 0 := sub_pos.mpr (h.b_strictMono (by decide : (0 : Fin 3) < 1))
  have hsub01 : b 1 - b 0 < a 1 - a 0 := lem1_sub h (by decide : (0 : Fin 3) < 1)
  have hdb_lt : b 1 - b 0 < a 2 := by omega
  have h21_pos : 1 ≤ skew (k := 4) a b 1 0 := skew_pos h (by decide : (0 : Fin 3) < 1)
  have hA_pos : 1 ≤ A := h.one_le_A
  have hB_pos : 1 ≤ B := h.one_le_B
  have hA_lt : A < a 2 ^ 3 := by
    have hA_le : A ≤ skew (k := 4) a b 1 0 * A := by
      calc
        A = 1 * A := (one_mul _).symm
        _ ≤ skew (k := 4) a b 1 0 * A := mul_le_mul_of_nonneg_right h21_pos (by omega)
    have hprod12 : a 1 * a 0 < a 2 * a 2 :=
      mul_lt_mul'' ha12 ha02 ha1_pos.le ha0_pos.le
    have hprod : a 1 * a 0 * (b 1 - b 0) < a 2 * a 2 * a 2 :=
      mul_lt_mul'' hprod12 hdb_lt (mul_pos ha1_pos ha0_pos).le hdb01.le
    have hskewA := skew_mul_A h 1 0
    have hpow : a 2 * a 2 * a 2 = a 2 ^ 3 := by ring
    omega
  have hn_lt : n < a 2 ^ 6 := by
    have hn_eq : n = A * B := h.eq_mul
    have hBA : B ≤ A := h.B_le_A
    have hn_le : n ≤ A * A := by
      rw [hn_eq]
      exact mul_le_mul_of_nonneg_left hBA (by omega)
    have hAA : A * A < a 2 ^ 3 * a 2 ^ 3 :=
      mul_lt_mul'' hA_lt hA_lt (by omega) (by positivity)
    have hpow : a 2 ^ 3 * a 2 ^ 3 = a 2 ^ 6 := by ring
    omega
  have ha2_le : a 2 ≤ 1148 * alpha1 a := a2_le_of_skew_le_five h h21 h31 h32
  have hpow_le : a 2 ^ 6 ≤ (1148 * alpha1 a) ^ 6 :=
    pow_le_pow_left₀ ha2_pos.le ha2_le 6
  have hn_int : n < (1148 * alpha1 a) ^ 6 := lt_of_lt_of_le hn_lt hpow_le
  exact_mod_cast hn_int

end Papers.arxiv_2508_02818

end
