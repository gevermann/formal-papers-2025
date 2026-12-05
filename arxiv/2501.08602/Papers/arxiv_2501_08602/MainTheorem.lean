module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kittipong Subwattanachai, "Formulas for the
   Generalized Frobenius Number of Triangular Numbers", arXiv:2501.08602,
   https://arxiv.org/abs/2501.08602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08602.Induction

/-!
# Main Generalized Frobenius Formulas for Consecutive Triangular Numbers

This module deduces the main explicit formulas for the generalized Frobenius number
$\mathrm{g}(t_n, t_{n+1}, t_{n+2}; s)$ of three consecutive triangular numbers, proves the
successive-difference formulas confirming Komatsu's conjecture, and verifies the explicit
specializations for $11 \le s \le 17$ from Kittipong Subwattanachai, *"Formulas for the
Generalized Frobenius Number of Triangular Numbers"* (`arXiv:2501.08602`).

## Main declarations

- `Papers.arxiv_2501_08602.evenBound_mono`, `evenBound_le_succ`,
  `oddBound_mono`, `oddBound_le_succ`:
  monotonicity of the parity threshold bounds $N_s^{\mathrm{even}}$ and $N_s^{\mathrm{odd}}$.
- `Papers.arxiv_2501_08602.four_dvd_tri_even_xy`, `four_dvd_tri_odd_xy`,
  `four_dvd_tri_even_qcd`, `four_dvd_tri_odd_qcd`:
  exact divisibility by $4$ of the formula numerators in the even and odd regimes.
- `Papers.arxiv_2501_08602.genFrobenius_tri_eq_xy`, `genFrobenius_tri_even_xy`,
  `genFrobenius_tri_odd_xy`, `genFrobenius_tri_eq_xy_of_not_specialB`:
  closed-form formulas in terms of $(x_s^{\mathrm{even}}, y_s^{\mathrm{even}}, x_s^{\mathrm{odd}},
  y_s^{\mathrm{odd}})$ under strict threshold bounds for all $s \in \mathbb{N}$ and $n > 0$,
  together with the non-strict boundary extension for $s \notin \mathbb{B}$.
- `Papers.arxiv_2501_08602.genFrobenius_tri_eq_qcd`,
  `genFrobenius_tri_eq_qcd_of_not_specialB`, `genFrobenius_tri_main_even`,
  `genFrobenius_tri_main_odd`, `genFrobenius_tri_main`,
  `genFrobenius_tri_main_of_not_specialB`, `genFrobenius_tri_zero`:
  closed-form formulas in terms of $(q_s, c_s, \delta_s)$, their literal real floor-square-root
  forms, and the $s = 0$ Robles-Pérez–Rosales specialization.
- `Papers.arxiv_2501_08602.genFrobenius_tri_succ_sub_of_not_specialB`,
  `genFrobenius_tri_succ_sub_of_not_specialB_div_two`,
  `genFrobenius_tri_succ_sub_even_of_specialB`, `genFrobenius_tri_succ_sub_odd_of_sq`,
  `genFrobenius_tri_succ_sub_odd_of_pronic`, `genFrobenius_tri_diff`:
  successive difference formulas $\mathrm{g}(t_n, t_{n+1}, t_{n+2}; s+1) -
  \mathrm{g}(t_n, t_{n+1}, t_{n+2}; s)$ both outside and inside $\mathbb{B}$.
- `Papers.arxiv_2501_08602.genFrobenius_tri_eleven`, `genFrobenius_tri_twelve`,
  `genFrobenius_tri_thirteen`, `genFrobenius_tri_fourteen`, `genFrobenius_tri_fifteen`,
  `genFrobenius_tri_sixteen`, `genFrobenius_tri_seventeen`:
  explicit formulas for $s = 11, 12, 13, 14, 15, 16, 17$.

## Source correspondence

- `main.tex`:
  - Introduction (`s = 0` formula): `genFrobenius_tri_zero`.
  - Theorem 1 and remark on $s \notin \mathbb{B}$:
    `genFrobenius_tri_eq_qcd`, `genFrobenius_tri_eq_qcd_of_not_specialB`,
    `genFrobenius_tri_main_even`, `genFrobenius_tri_main_odd`, `genFrobenius_tri_main`,
    `genFrobenius_tri_main_of_not_specialB`.
  - Theorem 2 (`\label{thm-different-of-g}`, Komatsu's conjecture):
    `genFrobenius_tri_succ_sub_of_not_specialB`,
    `genFrobenius_tri_succ_sub_of_not_specialB_div_two`,
    `genFrobenius_tri_succ_sub_even_of_specialB`, `genFrobenius_tri_succ_sub_odd_of_sq`,
    `genFrobenius_tri_succ_sub_odd_of_pronic`, `genFrobenius_tri_diff`.
  - Corollary 3 (`s = 11, \ldots, 17`): `genFrobenius_tri_eleven`, `genFrobenius_tri_twelve`,
    `genFrobenius_tri_thirteen`, `genFrobenius_tri_fourteen`, `genFrobenius_tri_fifteen`,
    `genFrobenius_tri_sixteen`, `genFrobenius_tri_seventeen`.
  - Theorem 5 and remark on $s \notin \mathbb{B}$:
    `genFrobenius_tri_eq_xy`, `genFrobenius_tri_even_xy`, `genFrobenius_tri_odd_xy`,
    `genFrobenius_tri_eq_xy_of_not_specialB`. GENERALIZES: drops the unused case restriction
    $s \in \{0, 1, 2\} \lor s \notin \mathbb{B}$ in Theorem 5 and relaxes $n \ge 2$ to $0 < n$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_08602

section BoundsAndDivisibility

/-- Monotonicity of the even threshold bound `evenBound`. -/
theorem evenBound_mono : Monotone evenBound := by
  intro a b hab
  rw [evenBound_def, evenBound_def]
  have hsq : Nat.sqrt (a + 1) ≤ Nat.sqrt (b + 1) := Nat.sqrt_le_sqrt (by omega)
  omega

/-- Step monotonicity `evenBound s ≤ evenBound (s + 1)`. -/
theorem evenBound_le_succ (s : ℕ) : evenBound s ≤ evenBound (s + 1) :=
  evenBound_mono (Nat.le_succ s)

/-- Monotonicity of the odd threshold bound `oddBound`. -/
theorem oddBound_mono : Monotone oddBound := by
  intro a b hab
  rw [oddBound_def, oddBound_def]
  have hsq : Nat.sqrt (4 * a + 5) ≤ Nat.sqrt (4 * b + 5) := Nat.sqrt_le_sqrt (by omega)
  omega

/-- Step monotonicity `oddBound s ≤ oddBound (s + 1)`. -/
theorem oddBound_le_succ (s : ℕ) : oddBound s ≤ oddBound (s + 1) :=
  oddBound_mono (Nat.le_succ s)

private lemma pos_of_evenBound_lt {n s : ℕ} (heven : Even n → evenBound s < (n : ℤ)) :
    0 < n := by
  by_contra hle
  have hn0 : n = 0 := by omega
  subst hn0
  have hlt := heven Even.zero
  have hge := evenBound_nonneg s
  omega

private lemma two_dvd_succ_mul_add_two (n : ℕ) : (2 : ℤ) ∣ ((n : ℤ) + 1) * (n + 2) := by
  rcases Nat.even_or_odd n with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · refine ⟨(2 * (u : ℤ) + 1) * (u + 1), ?_⟩
    push_cast
    ring
  · refine ⟨((u : ℤ) + 1) * (2 * u + 3), ?_⟩
    push_cast
    ring

private lemma four_dvd_tri_even_linear (a b : ℤ) {n : ℕ} (hn : Even n) :
    (4 : ℤ) ∣ ((n : ℤ) + 1) * (n + 2) * (a * n + 6 * b) := by
  rcases hn with ⟨u, rfl⟩
  refine ⟨(2 * (u : ℤ) + 1) * (u + 1) * (a * u + 3 * b), ?_⟩
  push_cast
  ring

private lemma four_dvd_tri_odd_linear {a b : ℤ} (hpar : (2 : ℤ) ∣ a + b) {n : ℕ}
    (hn : Odd n) :
    (4 : ℤ) ∣ ((n : ℤ) + 1) * (n + 2) * (a * n + b) := by
  rcases hn with ⟨u, rfl⟩
  rcases hpar with ⟨m, hm⟩
  refine ⟨((u : ℤ) + 1) * (2 * u + 3) * (a * u + m), ?_⟩
  have hsub : b = 2 * m - a := by omega
  rw [hsub]
  push_cast
  ring

/-- Exact divisibility by $4$ of the even-case $(x_s^{\mathrm{even}}, y_s^{\mathrm{even}})$
numerator. -/
theorem four_dvd_tri_even_xy (s : ℕ) {n : ℕ} (hn : Even n) :
    (4 : ℤ) ∣ ((n : ℤ) + 1) * (n + 2) *
      ((2 * (xEven s : ℤ) + (yEven s : ℤ) + 3) * n + 6 * (xEven s : ℤ)) :=
  four_dvd_tri_even_linear _ _ hn

/-- Exact divisibility by $4$ of the odd-case $(x_s^{\mathrm{odd}}, y_s^{\mathrm{odd}})$
numerator. -/
theorem four_dvd_tri_odd_xy (s : ℕ) {n : ℕ} (hn : Odd n) :
    (4 : ℤ) ∣ ((n : ℤ) + 1) * (n + 2) *
      (((xOdd s : ℤ) + 2 * (yOdd s : ℤ) + 3) * n + 3 * ((xOdd s : ℤ) - 1)) := by
  refine four_dvd_tri_odd_linear ?_ hn
  refine ⟨2 * (xOdd s : ℤ) + (yOdd s : ℤ), ?_⟩
  ring

/-- Exact divisibility by $4$ of the even-case $(q_s, c_s)$ numerator. -/
theorem four_dvd_tri_even_qcd (s : ℕ) {n : ℕ} (hn : Even n) :
    (4 : ℤ) ∣ ((n : ℤ) + 1) * (n + 2) * ((qParam s : ℤ) * n + 6 * (cParam s : ℤ)) :=
  four_dvd_tri_even_linear _ _ hn

/-- Exact divisibility by $4$ of the odd-case $(q_s, c_s, \delta_s)$ numerator. -/
theorem four_dvd_tri_odd_qcd (s : ℕ) {n : ℕ} (hn : Odd n) :
    (4 : ℤ) ∣ ((n : ℤ) + 1) * (n + 2) *
      ((qParam s : ℤ) * n + 6 * (cParam s : ℤ) - 3 * (deltaParam s : ℤ)) := by
  have hrew : (qParam s : ℤ) * n + 6 * (cParam s : ℤ) - 3 * (deltaParam s : ℤ) =
      (qParam s : ℤ) * n + (6 * (cParam s : ℤ) - 3 * (deltaParam s : ℤ)) := by ring
  rw [hrew]
  refine four_dvd_tri_odd_linear ?_ hn
  rw [qParam_def]
  refine ⟨(Nat.sqrt s : ℤ) + 1 + 3 * (cParam s : ℤ) - (deltaParam s : ℤ), ?_⟩
  push_cast
  ring

private lemma ediv_sub_one_sub {A B : ℤ} (hA : (4 : ℤ) ∣ A) (hB : (4 : ℤ) ∣ B) :
    (A / 4 - 1) - (B / 4 - 1) = (A - B) / 4 := by
  rcases hA with ⟨a, rfl⟩
  rcases hB with ⟨b, rfl⟩
  have hsub : 4 * a - 4 * b = 4 * (a - b) := by ring
  rw [hsub]
  omega

end BoundsAndDivisibility

section FormulasXY

private lemma genFrobenius_tri_eq_xy_of_reduced {n s : ℕ} (hn : 0 < n)
    (hred : Nat.genFrobenius ![triNum n, triNum (n + 1) / triGcd n, triNum (n + 2) / triGcd n] s =
      Nat.genFrobenius ![triNum (n + 1) / triGcd n, triNum (n + 2) / triGcd n]
          (if Even n then xEven s else xOdd s) +
        ((if Even n then yEven s else yOdd s : ℕ) : ℤ) * triNum n) :
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] s =
      if Even n then
        (((n : ℤ) + 1) * (n + 2) *
          ((2 * (xEven s : ℤ) + (yEven s : ℤ) + 3) * n + 6 * (xEven s : ℤ))) / 4 - 1
      else
        (((n : ℤ) + 1) * (n + 2) *
          (((xOdd s : ℤ) + 2 * (yOdd s : ℤ) + 3) * n + 3 * ((xOdd s : ℤ) - 1))) / 4 - 1 := by
  have hgcd : Nat.gcd (triNum n) (Nat.gcd (triNum (n + 1)) (triNum (n + 2))) = 1 := by
    rw [← univ_gcd_vecThree]
    exact univ_gcd_triNum_triple n
  have hbk := genFrobenius_vecThree_eq_mul_div_gcd (triNum_pos hn)
    (triNum_pos (Nat.succ_pos n)) (triNum_pos (Nat.succ_pos (n + 1))) hgcd s
  rw [← triGcd_def n, hred,
    Nat.genFrobenius_pair (triNum_succ_div_triGcd_pos n) (triNum_succ_succ_div_triGcd_pos n)
      (coprime_triNum_div_triGcd n)] at hbk
  rcases Nat.even_or_odd n with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · have h2u : u + u = 2 * u := by omega
    rw [h2u] at hbk ⊢
    have hev : Even (2 * u) := ⟨u, by omega⟩
    have hd1 : triGcd (2 * u) = u + 1 := by
      rw [triGcd_eq_ite, ite_eq_left hev]
      omega
    have ha : triNum (2 * u + 1) / triGcd (2 * u) = 2 * u + 1 := by
      rw [triNum_succ_div_triGcd_eq, ite_eq_left hev]
    have hb : triNum (2 * u + 2) / triGcd (2 * u) = 2 * u + 3 := by
      rw [triNum_succ_succ_div_triGcd_eq, ite_eq_left hev]
    simp only [hev, ↓reduceIte] at hbk ⊢
    rw [ha, hb, hd1] at hbk
    have hbk' : Nat.genFrobenius ![triNum (2 * u), triNum (2 * u + 1), triNum (2 * u + 2)] s =
        _ := hbk
    have h4 : (((2 * u : ℕ) : ℤ) + 1) * ((2 * u : ℕ) + 2) *
        ((2 * (xEven s : ℤ) + (yEven s : ℤ) + 3) * (2 * u : ℕ) + 6 * (xEven s : ℤ)) =
        4 * (Nat.genFrobenius ![triNum (2 * u), triNum (2 * u + 1), triNum (2 * u + 2)] s + 1) := by
      rw [hbk', triNum_two_mul]
      push_cast
      ring
    rw [h4]
    omega
  · have hnot : ¬ Even (2 * u + 1) := fun ⟨m, hm⟩ ↦ by omega
    have hd1 : triGcd (2 * u + 1) = 2 * u + 3 := by
      rw [triGcd_eq_ite, ite_eq_right hnot]
    have ha : triNum (2 * u + 1 + 1) / triGcd (2 * u + 1) = u + 1 := by
      rw [triNum_succ_div_triGcd_eq, ite_eq_right hnot]
      omega
    have hb : triNum (2 * u + 1 + 2) / triGcd (2 * u + 1) = u + 2 := by
      rw [triNum_succ_succ_div_triGcd_eq, ite_eq_right hnot]
      omega
    simp only [hnot, ↓reduceIte] at hbk ⊢
    rw [ha, hb, hd1] at hbk
    have hbk' : Nat.genFrobenius
        ![triNum (2 * u + 1), triNum (2 * u + 1 + 1), triNum (2 * u + 1 + 2)] s = _ := hbk
    have h4 : (((2 * u + 1 : ℕ) : ℤ) + 1) * ((2 * u + 1 : ℕ) + 2) *
        (((xOdd s : ℤ) + 2 * (yOdd s : ℤ) + 3) * (2 * u + 1 : ℕ) + 3 * ((xOdd s : ℤ) - 1)) =
        4 * (Nat.genFrobenius
          ![triNum (2 * u + 1), triNum (2 * u + 1 + 1), triNum (2 * u + 1 + 2)] s + 1) := by
      rw [hbk', triNum_two_mul_add_one]
      push_cast
      ring
    rw [h4]
    omega

/-- Closed-form formula for `Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] s`
in terms of `(xEven s, yEven s, xOdd s, yOdd s)` for all `0 < n` and `s : ℕ` above the strict
parity thresholds. -/
theorem genFrobenius_tri_eq_xy {n s : ℕ} (hn : 0 < n)
    (heven : Even n → evenBound s < (n : ℤ))
    (hodd : Odd n → oddBound s < (n : ℤ)) :
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] s =
      if Even n then
        (((n : ℤ) + 1) * (n + 2) *
          ((2 * (xEven s : ℤ) + (yEven s : ℤ) + 3) * n + 6 * (xEven s : ℤ))) / 4 - 1
      else
        (((n : ℤ) + 1) * (n + 2) *
          (((xOdd s : ℤ) + 2 * (yOdd s : ℤ) + 3) * n + 3 * ((xOdd s : ℤ) - 1))) / 4 - 1 :=
  genFrobenius_tri_eq_xy_of_reduced hn (genFrobenius_tri_reduced_eq hn heven hodd)

/-- Even-index closed-form formula in terms of `(xEven s, yEven s)` for `Even n` and
`evenBound s < n`. -/
theorem genFrobenius_tri_even_xy {n s : ℕ} (hn : Even n) (hbound : evenBound s < (n : ℤ)) :
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] s =
      (((n : ℤ) + 1) * (n + 2) *
        ((2 * (xEven s : ℤ) + (yEven s : ℤ) + 3) * n + 6 * (xEven s : ℤ))) / 4 - 1 := by
  have hpos : 0 < n := pos_of_evenBound_lt fun _ ↦ hbound
  have hxy := genFrobenius_tri_eq_xy hpos (fun _ ↦ hbound)
    (fun ho ↦ absurd ho (Nat.not_odd_iff_even.mpr hn))
  rwa [ite_eq_left hn] at hxy

/-- Odd-index closed-form formula in terms of `(xOdd s, yOdd s)` for `Odd n` and
`oddBound s < n`. -/
theorem genFrobenius_tri_odd_xy {n s : ℕ} (hn : Odd n) (hbound : oddBound s < (n : ℤ)) :
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] s =
      (((n : ℤ) + 1) * (n + 2) *
        (((xOdd s : ℤ) + 2 * (yOdd s : ℤ) + 3) * n + 3 * ((xOdd s : ℤ) - 1))) / 4 - 1 := by
  have hxy := genFrobenius_tri_eq_xy hn.pos (fun he ↦ absurd he (Nat.not_even_iff_odd.mpr hn))
    (fun _ ↦ hbound)
  rwa [ite_eq_right (Nat.not_even_iff_odd.mpr hn)] at hxy

/-- Non-strict boundary extension of `genFrobenius_tri_eq_xy` to `evenBound s ≤ n` and
`oddBound s ≤ n` when `¬ specialB s` and `0 < n`. -/
theorem genFrobenius_tri_eq_xy_of_not_specialB {n s : ℕ} (hs : ¬ specialB s) (hn : 0 < n)
    (heven : Even n → evenBound s ≤ (n : ℤ))
    (hodd : Odd n → oddBound s ≤ (n : ℤ)) :
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] s =
      if Even n then
        (((n : ℤ) + 1) * (n + 2) *
          ((2 * (xEven s : ℤ) + (yEven s : ℤ) + 3) * n + 6 * (xEven s : ℤ))) / 4 - 1
      else
        (((n : ℤ) + 1) * (n + 2) *
          (((xOdd s : ℤ) + 2 * (yOdd s : ℤ) + 3) * n + 3 * ((xOdd s : ℤ) - 1))) / 4 - 1 :=
  genFrobenius_tri_eq_xy_of_reduced hn
    (genFrobenius_tri_reduced_eq_of_not_specialB hs hn heven hodd)

end FormulasXY

section MainFormula

private lemma xy_to_qcd_expr (n s : ℕ) :
    (if Even n then
        (((n : ℤ) + 1) * (n + 2) *
          ((2 * (xEven s : ℤ) + (yEven s : ℤ) + 3) * n + 6 * (xEven s : ℤ))) / 4 - 1
      else
        (((n : ℤ) + 1) * (n + 2) *
          (((xOdd s : ℤ) + 2 * (yOdd s : ℤ) + 3) * n + 3 * ((xOdd s : ℤ) - 1))) / 4 - 1) =
      if Even n then
        (((n : ℤ) + 1) * (n + 2) * ((qParam s : ℤ) * n + 6 * (cParam s : ℤ))) / 4 - 1
      else
        (((n : ℤ) + 1) * (n + 2) *
          ((qParam s : ℤ) * n + 6 * (cParam s : ℤ) - 3 * (deltaParam s : ℤ))) / 4 - 1 := by
  have h1 : 2 * (xEven s : ℤ) + (yEven s : ℤ) + 3 = (qParam s : ℤ) := by
    exact_mod_cast two_mul_xEven_add_yEven_add_three s
  have h2 : (xEven s : ℤ) = (cParam s : ℤ) := by
    exact_mod_cast xEven_eq_cParam s
  have h3 : (xOdd s : ℤ) + 2 * (yOdd s : ℤ) + 3 = (qParam s : ℤ) := by
    exact_mod_cast xOdd_add_two_mul_yOdd_add_three s
  have h4 := three_mul_xOdd_sub_one s
  split_ifs
  · rw [h1, h2]
  · rw [h3, h4]
    ring_nf

/-- Main formula for `Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] s` in terms
of `(qParam s, cParam s, deltaParam s)` under strict threshold bounds. -/
theorem genFrobenius_tri_eq_qcd {n s : ℕ}
    (heven : Even n → evenBound s < (n : ℤ))
    (hodd : Odd n → oddBound s < (n : ℤ)) :
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] s =
      if Even n then
        (((n : ℤ) + 1) * (n + 2) * ((qParam s : ℤ) * n + 6 * (cParam s : ℤ))) / 4 - 1
      else
        (((n : ℤ) + 1) * (n + 2) *
          ((qParam s : ℤ) * n + 6 * (cParam s : ℤ) - 3 * (deltaParam s : ℤ))) / 4 - 1 := by
  have hn : 0 < n := pos_of_evenBound_lt heven
  rw [genFrobenius_tri_eq_xy hn heven hodd, xy_to_qcd_expr]

/-- Non-strict boundary extension of `genFrobenius_tri_eq_qcd` when `¬ specialB s` and
`0 < n`. -/
theorem genFrobenius_tri_eq_qcd_of_not_specialB {n s : ℕ} (hs : ¬ specialB s) (hn : 0 < n)
    (heven : Even n → evenBound s ≤ (n : ℤ))
    (hodd : Odd n → oddBound s ≤ (n : ℤ)) :
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] s =
      if Even n then
        (((n : ℤ) + 1) * (n + 2) * ((qParam s : ℤ) * n + 6 * (cParam s : ℤ))) / 4 - 1
      else
        (((n : ℤ) + 1) * (n + 2) *
          ((qParam s : ℤ) * n + 6 * (cParam s : ℤ) - 3 * (deltaParam s : ℤ))) / 4 - 1 := by
  rw [genFrobenius_tri_eq_xy_of_not_specialB hs hn heven hodd, xy_to_qcd_expr]

/-- Even-index main formula stated directly in terms of real square roots and integer floors. -/
theorem genFrobenius_tri_main_even {n s : ℕ} (hn : Even n)
    (hbound : 6 * Int.floor (Real.sqrt ((s : ℝ) + 1)) - 6 < (n : ℤ)) :
    let f : ℤ := Int.floor (Real.sqrt (s : ℝ))
    let δ : ℤ := if (s : ℤ) ≥ f ^ 2 + f then 1 else 0
    let q : ℤ := 2 * f + 2 + δ; let c : ℤ := (s : ℤ) - f ^ 2 - δ * f
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] s =
      (((n : ℤ) + 1) * (n + 2) * (q * n + 6 * c)) / 4 - 1 := by
  intro f δ q c
  have hb : evenBound s < (n : ℤ) := by rwa [evenBound_eq_floor_sqrt]
  have hmain := genFrobenius_tri_eq_qcd (fun _ ↦ hb)
    (fun ho ↦ absurd ho (Nat.not_odd_iff_even.mpr hn))
  rw [ite_eq_left hn] at hmain
  rw [hmain]
  have hδ : δ = (deltaParam s : ℤ) := (deltaParam_eq_real s).symm
  have hq : q = (qParam s : ℤ) := by dsimp only [q, f]; rw [hδ, qParam_eq_real]
  have hc : c = (cParam s : ℤ) := by dsimp only [c, f]; rw [hδ, cParam_eq_real]
  rw [hq, hc]

/-- Odd-index main formula stated directly in terms of real square roots and integer floors. -/
theorem genFrobenius_tri_main_odd {n s : ℕ} (hn : Odd n)
    (hbound : 6 * Int.floor ((Real.sqrt (4 * (s : ℝ) + 5) - 1) / 2) - 3 < (n : ℤ)) :
    let f : ℤ := Int.floor (Real.sqrt (s : ℝ))
    let δ : ℤ := if (s : ℤ) ≥ f ^ 2 + f then 1 else 0
    let q : ℤ := 2 * f + 2 + δ; let c : ℤ := (s : ℤ) - f ^ 2 - δ * f
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] s =
      (((n : ℤ) + 1) * (n + 2) * (q * n + 6 * c - 3 * δ)) / 4 - 1 := by
  intro f δ q c
  have hb : oddBound s < (n : ℤ) := by rwa [oddBound_eq_floor_sqrt]
  have hmain := genFrobenius_tri_eq_qcd
    (fun he ↦ absurd he (Nat.not_even_iff_odd.mpr hn)) (fun _ ↦ hb)
  rw [ite_eq_right (Nat.not_even_iff_odd.mpr hn)] at hmain
  rw [hmain]
  have hδ : δ = (deltaParam s : ℤ) := (deltaParam_eq_real s).symm
  have hq : q = (qParam s : ℤ) := by dsimp only [q, f]; rw [hδ, qParam_eq_real]
  have hc : c = (cParam s : ℤ) := by dsimp only [c, f]; rw [hδ, cParam_eq_real]
  rw [hδ, hq, hc]

/-- Combined main formula for `Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] s`
stated directly in terms of real square roots and integer floors. -/
theorem genFrobenius_tri_main {n s : ℕ}
    (heven : Even n → 6 * Int.floor (Real.sqrt ((s : ℝ) + 1)) - 6 < (n : ℤ))
    (hodd : Odd n → 6 * Int.floor ((Real.sqrt (4 * (s : ℝ) + 5) - 1) / 2) - 3 < (n : ℤ)) :
    let f : ℤ := Int.floor (Real.sqrt (s : ℝ))
    let δ : ℤ := if (s : ℤ) ≥ f ^ 2 + f then 1 else 0
    let q : ℤ := 2 * f + 2 + δ; let c : ℤ := (s : ℤ) - f ^ 2 - δ * f
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] s =
      if Even n then
        (((n : ℤ) + 1) * (n + 2) * (q * n + 6 * c)) / 4 - 1
      else
        (((n : ℤ) + 1) * (n + 2) * (q * n + 6 * c - 3 * δ)) / 4 - 1 := by
  intro f δ q c
  rcases Nat.even_or_odd n with he | ho
  · rw [ite_eq_left he]
    exact genFrobenius_tri_main_even he (heven he)
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
    exact genFrobenius_tri_main_odd ho (hodd ho)

/-- Non-strict boundary variant of `genFrobenius_tri_main` when `¬ specialB s` and `0 < n`. -/
theorem genFrobenius_tri_main_of_not_specialB {n s : ℕ} (hs : ¬ specialB s) (hn : 0 < n)
    (heven : Even n → 6 * Int.floor (Real.sqrt ((s : ℝ) + 1)) - 6 ≤ (n : ℤ))
    (hodd : Odd n → 6 * Int.floor ((Real.sqrt (4 * (s : ℝ) + 5) - 1) / 2) - 3 ≤ (n : ℤ)) :
    let f : ℤ := Int.floor (Real.sqrt (s : ℝ))
    let δ : ℤ := if (s : ℤ) ≥ f ^ 2 + f then 1 else 0
    let q : ℤ := 2 * f + 2 + δ; let c : ℤ := (s : ℤ) - f ^ 2 - δ * f
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] s =
      if Even n then
        (((n : ℤ) + 1) * (n + 2) * (q * n + 6 * c)) / 4 - 1
      else
        (((n : ℤ) + 1) * (n + 2) * (q * n + 6 * c - 3 * δ)) / 4 - 1 := by
  intro f δ q c
  have he' : Even n → evenBound s ≤ (n : ℤ) := fun he ↦ by
    rw [evenBound_eq_floor_sqrt]; exact heven he
  have ho' : Odd n → oddBound s ≤ (n : ℤ) := fun ho ↦ by
    rw [oddBound_eq_floor_sqrt]; exact hodd ho
  rw [genFrobenius_tri_eq_qcd_of_not_specialB hs hn he' ho']
  have hδ : δ = (deltaParam s : ℤ) := (deltaParam_eq_real s).symm
  have hq : q = (qParam s : ℤ) := by dsimp only [q, f]; rw [hδ, qParam_eq_real]
  have hc : c = (cParam s : ℤ) := by dsimp only [c, f]; rw [hδ, cParam_eq_real]
  rw [hδ, hq, hc]

/-- Classical Frobenius number formula ($s = 0$) for three consecutive triangular numbers. -/
theorem genFrobenius_tri_zero {n : ℕ} (hn : 0 < n) :
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] 0 =
      if Even n then
        (((n : ℤ) + 1) * (n + 2) * (3 * (n : ℤ))) / 4 - 1
      else
        (((n : ℤ) + 1) * (n + 2) * (3 * (n : ℤ) - 3)) / 4 - 1 := by
  have he' : Even n → evenBound 0 < (n : ℤ) := fun _ ↦ by
    rw [evenBound_zero]; exact_mod_cast hn
  have ho' : Odd n → oddBound 0 < (n : ℤ) := fun _ ↦ by
    rw [oddBound_zero]; omega
  rw [genFrobenius_tri_eq_qcd he' ho', qParam_zero, cParam_zero, deltaParam_zero]
  split_ifs <;> ring_nf

end MainFormula

section KomatsuDifference

private lemma genFrobenius_tri_succ_sub_even_eq {s n : ℕ} (hn : Even n)
    (hbound : evenBound (s + 1) < (n : ℤ)) :
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] (s + 1) -
        Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] s =
      (((n : ℤ) + 1) * (n + 2) *
        (((qParam (s + 1) : ℤ) - (qParam s : ℤ)) * n +
          6 * ((cParam (s + 1) : ℤ) - (cParam s : ℤ)))) / 4 := by
  have hs1 := genFrobenius_tri_eq_qcd (fun _ ↦ hbound)
    (fun ho ↦ absurd ho (Nat.not_odd_iff_even.mpr hn))
  have hs0 := genFrobenius_tri_eq_qcd (fun _ ↦ lt_of_le_of_lt (evenBound_le_succ s) hbound)
    (fun ho ↦ absurd ho (Nat.not_odd_iff_even.mpr hn))
  rw [ite_eq_left hn] at hs1 hs0
  rw [hs1, hs0, ediv_sub_one_sub (four_dvd_tri_even_qcd (s + 1) hn) (four_dvd_tri_even_qcd s hn)]
  congr 1
  ring

private lemma genFrobenius_tri_succ_sub_odd_eq {s n : ℕ} (hn : Odd n)
    (hbound : oddBound (s + 1) < (n : ℤ)) :
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] (s + 1) -
        Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] s =
      (((n : ℤ) + 1) * (n + 2) *
        (((qParam (s + 1) : ℤ) - (qParam s : ℤ)) * n +
          6 * ((cParam (s + 1) : ℤ) - (cParam s : ℤ)) -
          3 * ((deltaParam (s + 1) : ℤ) - (deltaParam s : ℤ)))) / 4 := by
  have hs1 := genFrobenius_tri_eq_qcd
    (fun he ↦ absurd he (Nat.not_even_iff_odd.mpr hn)) (fun _ ↦ hbound)
  have hs0 := genFrobenius_tri_eq_qcd
    (fun he ↦ absurd he (Nat.not_even_iff_odd.mpr hn))
    (fun _ ↦ lt_of_le_of_lt (oddBound_le_succ s) hbound)
  rw [ite_eq_right (Nat.not_even_iff_odd.mpr hn)] at hs1 hs0
  rw [hs1, hs0, ediv_sub_one_sub (four_dvd_tri_odd_qcd (s + 1) hn) (four_dvd_tri_odd_qcd s hn)]
  congr 1
  ring

/-- Successive difference formula when `s + 1 ∉ specialB`: the jump is `6(n + 1)(n + 2) / 4`. -/
theorem genFrobenius_tri_succ_sub_of_not_specialB {s n : ℕ} (hs : ¬ specialB (s + 1))
    (heven : Even n → evenBound (s + 1) < (n : ℤ))
    (hodd : Odd n → oddBound (s + 1) < (n : ℤ)) :
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] (s + 1) -
        Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] s =
      (6 * ((n : ℤ) + 1) * (n + 2)) / 4 := by
  have hq : qParam (s + 1) = qParam s := qParam_succ_of_not_specialB hs
  have hc : cParam (s + 1) = cParam s + 1 := cParam_succ_of_not_specialB hs
  have hd : deltaParam (s + 1) = deltaParam s := deltaParam_succ_of_not_specialB hs
  rcases Nat.even_or_odd n with he | ho
  · rw [genFrobenius_tri_succ_sub_even_eq he (heven he), hq, hc]
    congr 1
    push_cast
    ring
  · rw [genFrobenius_tri_succ_sub_odd_eq ho (hodd ho), hq, hc, hd]
    congr 1
    push_cast
    ring

/-- Equivalent half-denominator form `3(n + 1)(n + 2) / 2` of the successive difference formula
when `s + 1 ∉ specialB`. -/
theorem genFrobenius_tri_succ_sub_of_not_specialB_div_two {s n : ℕ} (hs : ¬ specialB (s + 1))
    (heven : Even n → evenBound (s + 1) < (n : ℤ))
    (hodd : Odd n → oddBound (s + 1) < (n : ℤ)) :
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] (s + 1) -
        Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] s =
      (3 * ((n : ℤ) + 1) * (n + 2)) / 2 := by
  rw [genFrobenius_tri_succ_sub_of_not_specialB hs heven hodd]
  obtain ⟨m, hm⟩ := two_dvd_succ_mul_add_two n
  have h4 : 6 * ((n : ℤ) + 1) * (n + 2) = 4 * (3 * m) := by
    calc
      6 * ((n : ℤ) + 1) * (n + 2) = 6 * (((n : ℤ) + 1) * (n + 2)) := by ring
      _ = 6 * (2 * m) := by rw [hm]
      _ = 4 * (3 * m) := by ring
  have h2 : 3 * ((n : ℤ) + 1) * (n + 2) = 2 * (3 * m) := by
    calc
      3 * ((n : ℤ) + 1) * (n + 2) = 3 * (((n : ℤ) + 1) * (n + 2)) := by ring
      _ = 3 * (2 * m) := by rw [hm]
      _ = 2 * (3 * m) := by ring
  rw [h4, h2]
  omega

/-- Successive difference formula at an even index `n` when `s + 1 ∈ specialB`. -/
theorem genFrobenius_tri_succ_sub_even_of_specialB {s n k : ℕ} (hn : Even n) (hk : 1 ≤ k)
    (hB : s + 1 = k ^ 2 ∨ s + 1 = k * (k + 1)) (hbound : evenBound (s + 1) < (n : ℤ)) :
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] (s + 1) -
        Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] s =
      (((n : ℤ) - 6 * (k : ℤ) + 6) * (n + 1) * (n + 2)) / 4 := by
  have hdiff : (qParam (s + 1) : ℤ) - (qParam s : ℤ) = 1 ∧
      (cParam (s + 1) : ℤ) - (cParam s : ℤ) = 1 - (k : ℤ) := by
    rcases hB with hsq | hpr
    · obtain ⟨hq, hc, _⟩ := param_diff_of_succ_eq_sq hk hsq
      exact ⟨hq, hc⟩
    · obtain ⟨hq, hc, _⟩ := param_diff_of_succ_eq_pronic hk hpr
      exact ⟨hq, hc⟩
  rw [genFrobenius_tri_succ_sub_even_eq hn hbound, hdiff.1, hdiff.2]
  congr 1
  ring

/-- Successive difference formula at an odd index `n` when `s + 1 = k ^ 2`. -/
theorem genFrobenius_tri_succ_sub_odd_of_sq {s n k : ℕ} (hn : Odd n)
    (hsq : s + 1 = k ^ 2) (hbound : oddBound (s + 1) < (n : ℤ)) :
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] (s + 1) -
        Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] s =
      (((n : ℤ) - 6 * (k : ℤ) + 9) * (n + 1) * (n + 2)) / 4 := by
  have hk : 1 ≤ k := by
    cases k with
    | zero => simp at hsq
    | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨hq, hc, hd⟩ := param_diff_of_succ_eq_sq hk hsq
  rw [genFrobenius_tri_succ_sub_odd_eq hn hbound, hq, hc, hd]
  congr 1
  ring

/-- Successive difference formula at an odd index `n` when `s + 1 = k * (k + 1)`. -/
theorem genFrobenius_tri_succ_sub_odd_of_pronic {s n k : ℕ} (hn : Odd n)
    (hpr : s + 1 = k * (k + 1)) (hbound : oddBound (s + 1) < (n : ℤ)) :
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] (s + 1) -
        Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] s =
      (((n : ℤ) - 6 * (k : ℤ) + 3) * (n + 1) * (n + 2)) / 4 := by
  have hk : 1 ≤ k := by
    cases k with
    | zero => simp at hpr
    | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨hq, hc, hd⟩ := param_diff_of_succ_eq_pronic hk hpr
  rw [genFrobenius_tri_succ_sub_odd_eq hn hbound, hq, hc, hd]
  congr 1
  ring

/-- Combined successive-difference theorem confirming Komatsu's conjecture under the literal real
floor-square-root threshold bounds at `s + 1`. -/
theorem genFrobenius_tri_diff {s n : ℕ}
    (heven : Even n → 6 * Int.floor (Real.sqrt (((s + 1 : ℕ) : ℝ) + 1)) - 6 < (n : ℤ))
    (hodd : Odd n →
      6 * Int.floor ((Real.sqrt (4 * ((s + 1 : ℕ) : ℝ) + 5) - 1) / 2) - 3 < (n : ℤ)) :
    (¬ specialB (s + 1) →
      Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] (s + 1) -
          Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] s =
        (6 * ((n : ℤ) + 1) * (n + 2)) / 4) ∧
    (Even n → ∀ {k : ℕ}, 1 ≤ k → (s + 1 = k ^ 2 ∨ s + 1 = k * (k + 1)) →
      Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] (s + 1) -
          Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] s =
        (((n : ℤ) - 6 * (k : ℤ) + 6) * (n + 1) * (n + 2)) / 4) ∧
    (Odd n →
      (∀ {k : ℕ}, s + 1 = k ^ 2 →
        Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] (s + 1) -
            Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] s =
          (((n : ℤ) - 6 * (k : ℤ) + 9) * (n + 1) * (n + 2)) / 4) ∧
      (∀ {k : ℕ}, s + 1 = k * (k + 1) →
        Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] (s + 1) -
            Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] s =
          (((n : ℤ) - 6 * (k : ℤ) + 3) * (n + 1) * (n + 2)) / 4)) := by
  have he' : Even n → evenBound (s + 1) < (n : ℤ) := fun he ↦ by
    rw [evenBound_eq_floor_sqrt]; exact heven he
  have ho' : Odd n → oddBound (s + 1) < (n : ℤ) := fun ho ↦ by
    rw [oddBound_eq_floor_sqrt]; exact hodd ho
  refine ⟨fun hs ↦ genFrobenius_tri_succ_sub_of_not_specialB hs he' ho',
    fun he k hk hB ↦ genFrobenius_tri_succ_sub_even_of_specialB he hk hB (he' he),
    fun ho ↦ ⟨fun hsq ↦ genFrobenius_tri_succ_sub_odd_of_sq ho hsq (ho' ho),
      fun hpr ↦ genFrobenius_tri_succ_sub_odd_of_pronic ho hpr (ho' ho)⟩⟩

end KomatsuDifference

section CorollaryExamples

private lemma not_specialB_of_block {s k i : ℕ} (hi : i ≤ 2 * k + 1) (hs : s = k * (k + 1) + i)
    (hi0 : i ≠ 0) (hik : i ≠ k + 1) : ¬ specialB s := by
  rw [not_specialB_iff_blockRem]
  right
  obtain ⟨hidx, hrem⟩ := blockIdx_eq_of_eq hi hs
  omega

private lemma eval_qcd_block_le {s k i : ℕ} (hi : i ≤ 2 * k + 1) (hs : s = k * (k + 1) + i)
    (hik : i ≤ k) :
    qParam s = 2 * k + 3 ∧ cParam s = i ∧ deltaParam s = 1 := by
  simp [hs, qParam_add_block_eq hi, cParam_add_block_eq hi, deltaParam_add_block_eq hi, hik]

private lemma eval_qcd_block_gt {s k i : ℕ} (hi : i ≤ 2 * k + 1) (hs : s = k * (k + 1) + i)
    (hik : ¬ i ≤ k) :
    qParam s = 2 * k + 4 ∧ cParam s = i - k - 1 ∧ deltaParam s = 0 := by
  simp [hs, qParam_add_block_eq hi, cParam_add_block_eq hi, deltaParam_add_block_eq hi, hik]

private lemma genFrobenius_tri_of_not_specialB_block_le {n s k i : ℕ} (hi : i ≤ 2 * k + 1)
    (hs : s = k * (k + 1) + i) (hi0 : i ≠ 0) (hik : i < k)
    (heven : Even n → 6 * (k : ℤ) - 6 ≤ (n : ℤ))
    (hodd : Odd n → 6 * (k : ℤ) - 3 ≤ (n : ℤ)) :
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] s =
      if Even n then
        (((n : ℤ) + 1) * (n + 2) * ((2 * (k : ℤ) + 3) * n + 6 * i)) / 4 - 1
      else
        (((n : ℤ) + 1) * (n + 2) * ((2 * (k : ℤ) + 3) * n + 6 * i - 3)) / 4 - 1 := by
  have hkpos : 1 ≤ k := by omega
  have hpos : 0 < n := by
    rcases Nat.even_or_odd n with he | ho
    · have hle := heven he
      omega
    · exact ho.pos
  have hnots : ¬ specialB s := not_specialB_of_block hi hs hi0 (by omega)
  have he' : Even n → evenBound s ≤ (n : ℤ) := fun he ↦ by
    rw [hs, evenBound_add_block_eq hi, ite_eq_left hik]
    exact heven he
  have ho' : Odd n → oddBound s ≤ (n : ℤ) := fun ho ↦ by
    rw [hs, oddBound_add_block_eq hi, ite_eq_left (by omega : i ≤ 2 * k)]
    exact hodd ho
  obtain ⟨hq, hc, hd⟩ := eval_qcd_block_le hi hs hik.le
  rw [genFrobenius_tri_eq_qcd_of_not_specialB hnots hpos he' ho', hq, hc, hd]
  push_cast
  split_ifs <;> ring_nf

private lemma genFrobenius_tri_of_not_specialB_block_gt {n s k i : ℕ} (hi : i ≤ 2 * k + 1)
    (hs : s = k * (k + 1) + i) (hk1 : k + 1 < i)
    (heven : Even n → 6 * (k : ℤ) ≤ (n : ℤ))
    (hodd : Odd n → (if i ≤ 2 * k then 6 * (k : ℤ) - 3 else 6 * (k : ℤ) + 3) ≤ (n : ℤ)) :
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] s =
      (((n : ℤ) + 1) * (n + 2) *
        ((2 * (k : ℤ) + 4) * n + 6 * ((i - k - 1 : ℕ) : ℤ))) / 4 - 1 := by
  have hpos : 0 < n := by
    rcases Nat.even_or_odd n with he | ho
    · have hle := heven he
      have hk1' : 1 ≤ k := by omega
      omega
    · exact ho.pos
  have hnots : ¬ specialB s := not_specialB_of_block hi hs (by omega) (by omega)
  have he' : Even n → evenBound s ≤ (n : ℤ) := fun he ↦ by
    rw [hs, evenBound_add_block_eq hi, ite_eq_right (by omega : ¬ i < k)]
    exact heven he
  have ho' : Odd n → oddBound s ≤ (n : ℤ) := fun ho ↦ by
    rw [hs, oddBound_add_block_eq hi]
    exact hodd ho
  obtain ⟨hq, hc, hd⟩ := eval_qcd_block_gt hi hs (by omega : ¬ i ≤ k)
  rw [genFrobenius_tri_eq_qcd_of_not_specialB hnots hpos he' ho', hq, hc, hd]
  push_cast
  split_ifs <;> ring_nf

/-- Explicit formula for $s = 11$ when $n = 12$ or $n \ge 14$. -/
theorem genFrobenius_tri_eleven {n : ℕ} (hn : n = 12 ∨ 14 ≤ n) :
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] 11 =
      (((n : ℤ) + 1) * (n + 2) * (8 * (n : ℤ) + 12)) / 4 - 1 := by
  have he : Even n → 6 * (2 : ℤ) ≤ (n : ℤ) := fun _ ↦ by omega
  have ho : Odd n →
      (if (5 : ℕ) ≤ 2 * 2 then 6 * (2 : ℤ) - 3 else 6 * (2 : ℤ) + 3) ≤ (n : ℤ) := fun hodd ↦ by
    have hne : n ≠ 12 := fun h12 ↦ by subst h12; exact (by decide : ¬ Odd 12) hodd
    rcases hodd with ⟨u, rfl⟩
    omega
  rw [genFrobenius_tri_of_not_specialB_block_gt (s := 11) (k := 2) (i := 5)
    (by decide) rfl (by decide) he ho]
  norm_num

/-- Explicit formula for $s = 12$ when $n \ge 14$ is even or $n \ge 17$ is odd. -/
theorem genFrobenius_tri_twelve {n : ℕ} (heven : Even n → 14 ≤ n) (hodd : Odd n → 17 ≤ n) :
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] 12 =
      if Even n then
        (((n : ℤ) + 1) * (n + 2) * (9 * (n : ℤ))) / 4 - 1
      else
        (((n : ℤ) + 1) * (n + 2) * (9 * (n : ℤ) - 3)) / 4 - 1 := by
  have he' : Even n → evenBound 12 < (n : ℤ) := fun he ↦ by
    rw [show (12 : ℕ) = 3 * (3 + 1) + 0 from rfl, evenBound_add_block_eq (by decide)]
    have h14 := heven he
    simp; omega
  have ho' : Odd n → oddBound 12 < (n : ℤ) := fun ho ↦ by
    rw [show (12 : ℕ) = 3 * (3 + 1) + 0 from rfl, oddBound_add_block_eq (by decide)]
    have h17 := hodd ho
    simp; omega
  obtain ⟨hq, hc, hd⟩ := eval_qcd_block_le (s := 12) (k := 3) (i := 0) (by decide) rfl (by decide)
  rw [genFrobenius_tri_eq_qcd he' ho', hq, hc, hd]
  split_ifs <;> ring_nf

/-- Explicit formula for $s = 13$ when $n \ge 12$ is even or $n \ge 15$ is odd. -/
theorem genFrobenius_tri_thirteen {n : ℕ} (heven : Even n → 12 ≤ n) (hodd : Odd n → 15 ≤ n) :
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] 13 =
      if Even n then
        (((n : ℤ) + 1) * (n + 2) * (9 * (n : ℤ) + 6)) / 4 - 1
      else
        (((n : ℤ) + 1) * (n + 2) * (9 * (n : ℤ) + 3)) / 4 - 1 := by
  have he : Even n → 6 * (3 : ℤ) - 6 ≤ (n : ℤ) := fun hev ↦ by have h12 := heven hev; omega
  have ho : Odd n → 6 * (3 : ℤ) - 3 ≤ (n : ℤ) := fun hodd' ↦ by have h15 := hodd hodd'; omega
  rw [genFrobenius_tri_of_not_specialB_block_le (s := 13) (k := 3) (i := 1)
    (by decide) rfl (by decide) (by decide) he ho]
  split_ifs <;> ring_nf

/-- Explicit formula for $s = 14$ when $n \ge 12$ is even or $n \ge 15$ is odd. -/
theorem genFrobenius_tri_fourteen {n : ℕ} (heven : Even n → 12 ≤ n) (hodd : Odd n → 15 ≤ n) :
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] 14 =
      if Even n then
        (((n : ℤ) + 1) * (n + 2) * (9 * (n : ℤ) + 12)) / 4 - 1
      else
        (((n : ℤ) + 1) * (n + 2) * (9 * (n : ℤ) + 9)) / 4 - 1 := by
  have he : Even n → 6 * (3 : ℤ) - 6 ≤ (n : ℤ) := fun hev ↦ by have h12 := heven hev; omega
  have ho : Odd n → 6 * (3 : ℤ) - 3 ≤ (n : ℤ) := fun hodd' ↦ by have h15 := hodd hodd'; omega
  rw [genFrobenius_tri_of_not_specialB_block_le (s := 14) (k := 3) (i := 2)
    (by decide) rfl (by decide) (by decide) he ho]
  split_ifs <;> ring_nf

/-- Explicit formula for $s = 15$ when $n \ge 18$ is even or $n \ge 15$ is odd. -/
theorem genFrobenius_tri_fifteen {n : ℕ} (heven : Even n → 18 ≤ n) (hodd : Odd n → 15 ≤ n) :
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] 15 =
      if Even n then
        (((n : ℤ) + 1) * (n + 2) * (9 * (n : ℤ) + 18)) / 4 - 1
      else
        (((n : ℤ) + 1) * (n + 2) * (9 * (n : ℤ) + 15)) / 4 - 1 := by
  have hpos : 0 < n := by
    rcases Nat.even_or_odd n with he | ho
    · have h18 := heven he; omega
    · exact ho.pos
  have hnots : ¬ specialB 15 := not_specialB_of_block (s := 15) (k := 3) (i := 3)
    (by decide) rfl (by decide) (by decide)
  have he' : Even n → evenBound 15 ≤ (n : ℤ) := fun he ↦ by
    rw [show (15 : ℕ) = 3 * (3 + 1) + 3 from rfl, evenBound_add_block_eq (by decide)]
    have h18 := heven he
    simp; omega
  have ho' : Odd n → oddBound 15 ≤ (n : ℤ) := fun ho ↦ by
    rw [show (15 : ℕ) = 3 * (3 + 1) + 3 from rfl, oddBound_add_block_eq (by decide)]
    have h15 := hodd ho
    simp; omega
  obtain ⟨hq, hc, hd⟩ := eval_qcd_block_le (s := 15) (k := 3) (i := 3) (by decide) rfl (by decide)
  rw [genFrobenius_tri_eq_qcd_of_not_specialB hnots hpos he' ho', hq, hc, hd]
  split_ifs <;> ring_nf

/-- Explicit formula for $s = 16$ when $n = 17$ or $n \ge 19$. -/
theorem genFrobenius_tri_sixteen {n : ℕ} (hn : n = 17 ∨ 19 ≤ n) :
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] 16 =
      (((n : ℤ) + 1) * (n + 2) * (10 * (n : ℤ))) / 4 - 1 := by
  have he' : Even n → evenBound 16 < (n : ℤ) := fun hev ↦ by
    rw [show (16 : ℕ) = 3 * (3 + 1) + 4 from rfl, evenBound_add_block_eq (by decide)]
    have hne : n ≠ 17 := fun h17 ↦ by subst h17; exact (by decide : ¬ Even 17) hev
    simp; omega
  have ho' : Odd n → oddBound 16 < (n : ℤ) := fun _ ↦ by
    rw [show (16 : ℕ) = 3 * (3 + 1) + 4 from rfl, oddBound_add_block_eq (by decide)]
    simp; omega
  obtain ⟨hq, hc, hd⟩ := eval_qcd_block_gt (s := 16) (k := 3) (i := 4) (by decide) rfl (by decide)
  rw [genFrobenius_tri_eq_qcd he' ho', hq, hc, hd]
  split_ifs <;> ring_nf

/-- Explicit formula for $s = 17$ when $n = 15$ or $n \ge 17$. -/
theorem genFrobenius_tri_seventeen {n : ℕ} (hn : n = 15 ∨ 17 ≤ n) :
    Nat.genFrobenius ![triNum n, triNum (n + 1), triNum (n + 2)] 17 =
      (((n : ℤ) + 1) * (n + 2) * (10 * (n : ℤ) + 6)) / 4 - 1 := by
  have he : Even n → 6 * (3 : ℤ) ≤ (n : ℤ) := fun hev ↦ by
    have hne1 : n ≠ 15 := fun h15 ↦ by subst h15; exact (by decide : ¬ Even 15) hev
    rcases hev with ⟨u, rfl⟩
    omega
  have ho : Odd n →
      (if (5 : ℕ) ≤ 2 * 3 then 6 * (3 : ℤ) - 3 else 6 * (3 : ℤ) + 3) ≤ (n : ℤ) := fun _ ↦ by
    simp; omega
  rw [genFrobenius_tri_of_not_specialB_block_gt (s := 17) (k := 3) (i := 5)
    (by decide) rfl (by decide) he ho]
  norm_num

end CorollaryExamples

end Papers.arxiv_2501_08602
