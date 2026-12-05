module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohsan Raza, Nikola Tuneski, "The Third Hankel determinant for inverse coefficients of bounded
turning functions", arXiv:2506.16212 (v1), https://arxiv.org/abs/2506.16212. Original paper
copyright (c) 2025 Mohsan Raza, Nikola Tuneski, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bivariate Polynomial Upper Bounds for Third Hankel Determinants

Exact algebraic upper bounds on the unit square `[0, 1] × [0, 1]` for the four degree-`(6, 4)`
bivariate bounding polynomials arising in the proofs of Theorems 2.1 and 2.2 of Raza–Tuneski
(`arXiv:2506.16212v1`).

Rather than relying on numerical root-finding approximations for interior critical points, each
polynomial difference (`2816 - g`, `2816 - g₁`, `1166400 - h - 31104 (s - u)²`, and
`1166400 - h₁`) is expanded explicitly in the nonnegative degree-`(6, 4)` Bernstein basis
`sⁱ (1 - s)⁶⁻ⁱ uʲ (1 - u)⁴⁻ʲ` with verified nonnegative integer coefficients.

## Main declarations

- `Papers.arxiv_2506_16212.boundedTurningPoly`, `Papers.arxiv_2506_16212.boundedTurningPolyAlt`:
  the bounding polynomials $g(s, u)$ and $g_1(s, u)$ for the bounded turning class $\mathcal{R}$.
- `Papers.arxiv_2506_16212.boundedTurningPoly_le`,
  `Papers.arxiv_2506_16212.boundedTurningPolyAlt_le`: exact upper bounds
  `boundedTurningPoly s u ≤ 2816` and `boundedTurningPolyAlt s u ≤ 2816` on `[0, 1] × [0, 1]`.
- `Papers.arxiv_2506_16212.chichraPoly`, `Papers.arxiv_2506_16212.chichraPolyAlt`: the bounding
  polynomials $h(s, u)$ and $h_1(s, u)$ for the Chichra class $\mathcal{R}_1$.
- `Papers.arxiv_2506_16212.chichraPoly_le`, `Papers.arxiv_2506_16212.chichraPolyAlt_le`: exact
  upper bounds `chichraPoly s u ≤ 1166400` and `chichraPolyAlt s u ≤ 1166400` on `[0, 1] × [0, 1]`.

## Source correspondence

In `H31_inverse_bounded_turning.tex` (`arXiv:2506.16212v1`):

- Proof of Theorem 2.1 (`\label{th1}`, bounding polynomials $g, g_1 \le 2816$):
  `Papers.arxiv_2506_16212.boundedTurningPoly`,
  `Papers.arxiv_2506_16212.boundedTurningPoly_def`,
  `Papers.arxiv_2506_16212.boundedTurningPoly_le`,
  `Papers.arxiv_2506_16212.boundedTurningPolyAlt`,
  `Papers.arxiv_2506_16212.boundedTurningPolyAlt_def`,
  `Papers.arxiv_2506_16212.boundedTurningPolyAlt_le`.
- Proof of Theorem 2.2 (`\label{H3.0}`, bounding polynomials $h, h_1 \le 1166400$):
  `Papers.arxiv_2506_16212.chichraPoly`, `Papers.arxiv_2506_16212.chichraPoly_def`,
  `Papers.arxiv_2506_16212.chichraPoly_le`, `Papers.arxiv_2506_16212.chichraPolyAlt`,
  `Papers.arxiv_2506_16212.chichraPolyAlt_def`, `Papers.arxiv_2506_16212.chichraPolyAlt_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16212

private def bernsteinRow4 (c0 c1 c2 c3 c4 : ℕ) (u : ℝ) : ℝ :=
  (c0 : ℝ) * (1 - u) ^ 4 + (c1 : ℝ) * u * (1 - u) ^ 3 + (c2 : ℝ) * u ^ 2 * (1 - u) ^ 2 +
    (c3 : ℝ) * u ^ 3 * (1 - u) + (c4 : ℝ) * u ^ 4

private lemma bernsteinRow4_nonneg (c0 c1 c2 c3 c4 : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ bernsteinRow4 c0 c1 c2 c3 c4 u := by
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  dsimp only [bernsteinRow4]
  positivity

private def bernsteinGrid64 (r0 r1 r2 r3 r4 r5 r6 s : ℝ) : ℝ :=
  r0 * (1 - s) ^ 6 + r1 * s * (1 - s) ^ 5 + r2 * s ^ 2 * (1 - s) ^ 4 +
    r3 * s ^ 3 * (1 - s) ^ 3 + r4 * s ^ 4 * (1 - s) ^ 2 + r5 * s ^ 5 * (1 - s) + r6 * s ^ 6

private lemma bernsteinGrid64_nonneg {r0 r1 r2 r3 r4 r5 r6 s : ℝ} (h0 : 0 ≤ r0) (h1 : 0 ≤ r1)
    (h2 : 0 ≤ r2) (h3 : 0 ≤ r3) (h4 : 0 ≤ r4) (h5 : 0 ≤ r5) (h6 : 0 ≤ r6) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : 0 ≤ bernsteinGrid64 r0 r1 r2 r3 r4 r5 r6 s := by
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  dsimp only [bernsteinGrid64]
  positivity

private lemma le_of_bernstein_eq {val cap extra : ℝ} {c : Fin 7 → Fin 5 → ℕ} {s u : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hex : 0 ≤ extra)
    (hid :
      cap - val - extra =
        bernsteinGrid64
          (bernsteinRow4 (c 0 0) (c 0 1) (c 0 2) (c 0 3) (c 0 4) u)
          (bernsteinRow4 (c 1 0) (c 1 1) (c 1 2) (c 1 3) (c 1 4) u)
          (bernsteinRow4 (c 2 0) (c 2 1) (c 2 2) (c 2 3) (c 2 4) u)
          (bernsteinRow4 (c 3 0) (c 3 1) (c 3 2) (c 3 3) (c 3 4) u)
          (bernsteinRow4 (c 4 0) (c 4 1) (c 4 2) (c 4 3) (c 4 4) u)
          (bernsteinRow4 (c 5 0) (c 5 1) (c 5 2) (c 5 3) (c 5 4) u)
          (bernsteinRow4 (c 6 0) (c 6 1) (c 6 2) (c 6 3) (c 6 4) u)
          s) :
    val ≤ cap := by
  have hnonneg :
      0 ≤
        bernsteinGrid64
          (bernsteinRow4 (c 0 0) (c 0 1) (c 0 2) (c 0 3) (c 0 4) u)
          (bernsteinRow4 (c 1 0) (c 1 1) (c 1 2) (c 1 3) (c 1 4) u)
          (bernsteinRow4 (c 2 0) (c 2 1) (c 2 2) (c 2 3) (c 2 4) u)
          (bernsteinRow4 (c 3 0) (c 3 1) (c 3 2) (c 3 3) (c 3 4) u)
          (bernsteinRow4 (c 4 0) (c 4 1) (c 4 2) (c 4 3) (c 4 4) u)
          (bernsteinRow4 (c 5 0) (c 5 1) (c 5 2) (c 5 3) (c 5 4) u)
          (bernsteinRow4 (c 6 0) (c 6 1) (c 6 2) (c 6 3) (c 6 4) u)
          s :=
    bernsteinGrid64_nonneg
      (bernsteinRow4_nonneg _ _ _ _ _ hu0 hu1) (bernsteinRow4_nonneg _ _ _ _ _ hu0 hu1)
      (bernsteinRow4_nonneg _ _ _ _ _ hu0 hu1) (bernsteinRow4_nonneg _ _ _ _ _ hu0 hu1)
      (bernsteinRow4_nonneg _ _ _ _ _ hu0 hu1) (bernsteinRow4_nonneg _ _ _ _ _ hu0 hu1)
      (bernsteinRow4_nonneg _ _ _ _ _ hu0 hu1) hs0 hs1
  linarith

/-- The Case A bounding polynomial $g(s, u)$ for the bounded turning class $\mathcal{R}$. -/
def boundedTurningPoly (s u : ℝ) : ℝ :=
  208 * s ^ 6 +
    16 * u * (1 - s ^ 2) *
      (132 * s ^ 4 + 6 * s ^ 2 * (50 - 41 * s ^ 2) * u +
        4 * (35 * s ^ 4 - 61 * s ^ 2 + 44) * u ^ 2 + 9 * s ^ 2 * (1 - s ^ 2) * u ^ 3) +
    288 * s * (1 - s ^ 2) * (1 - u ^ 2) *
      ((1 - s ^ 2) * u ^ 2 + 2 * (3 + s ^ 2) * u + 3 * s ^ 2) +
    144 * (1 - s ^ 2) * (1 - u ^ 2) * ((1 - s ^ 2) * (15 + u ^ 2) + 8 * s ^ 2 * u)

/-- Definitional formula for `Papers.arxiv_2506_16212.boundedTurningPoly`. -/
theorem boundedTurningPoly_def (s u : ℝ) :
    boundedTurningPoly s u =
      208 * s ^ 6 +
        16 * u * (1 - s ^ 2) *
          (132 * s ^ 4 + 6 * s ^ 2 * (50 - 41 * s ^ 2) * u +
            4 * (35 * s ^ 4 - 61 * s ^ 2 + 44) * u ^ 2 + 9 * s ^ 2 * (1 - s ^ 2) * u ^ 3) +
        288 * s * (1 - s ^ 2) * (1 - u ^ 2) *
          ((1 - s ^ 2) * u ^ 2 + 2 * (3 + s ^ 2) * u + 3 * s ^ 2) +
        144 * (1 - s ^ 2) * (1 - u ^ 2) * ((1 - s ^ 2) * (15 + u ^ 2) + 8 * s ^ 2 * u) := by
  rw [boundedTurningPoly]

/-- The Case B bounding polynomial $g_1(s, u)$ for the bounded turning class $\mathcal{R}$. -/
def boundedTurningPolyAlt (s u : ℝ) : ℝ :=
  208 * s ^ 6 +
    16 * u * (1 - s ^ 2) *
      (132 * s ^ 4 + 6 * s ^ 2 * (50 - 41 * s ^ 2) * u +
        4 * (35 * s ^ 4 - 61 * s ^ 2 + 44) * u ^ 2 + 9 * s ^ 2 * (1 - s ^ 2) * u ^ 3) +
    288 * s * (1 - s ^ 2) * (1 - u ^ 2) *
      ((1 - s ^ 2) * u ^ 2 + 2 * (3 + s ^ 2) * u + 3 * s ^ 2) +
    1152 * (1 - s ^ 2) * (1 - u ^ 2) * (2 * (1 - s ^ 2) * u + s ^ 2)

/-- Definitional formula for `Papers.arxiv_2506_16212.boundedTurningPolyAlt`. -/
theorem boundedTurningPolyAlt_def (s u : ℝ) :
    boundedTurningPolyAlt s u =
      208 * s ^ 6 +
        16 * u * (1 - s ^ 2) *
          (132 * s ^ 4 + 6 * s ^ 2 * (50 - 41 * s ^ 2) * u +
            4 * (35 * s ^ 4 - 61 * s ^ 2 + 44) * u ^ 2 + 9 * s ^ 2 * (1 - s ^ 2) * u ^ 3) +
        288 * s * (1 - s ^ 2) * (1 - u ^ 2) *
          ((1 - s ^ 2) * u ^ 2 + 2 * (3 + s ^ 2) * u + 3 * s ^ 2) +
        1152 * (1 - s ^ 2) * (1 - u ^ 2) * (2 * (1 - s ^ 2) * u + s ^ 2) := by
  rw [boundedTurningPolyAlt]

/-- Sharp upper bound `boundedTurningPoly s u ≤ 2816` for all `s, u ∈ [0, 1]`. -/
theorem boundedTurningPoly_le {s u : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    boundedTurningPoly s u ≤ 2816 := by
  let c : Fin 7 → Fin 5 → ℕ := fun i j ↦ match i.1, j.1 with
      | 0, 0 => 656   | 0, 1 => 2624   | 0, 2 => 5952   | 0, 3 => 3840  | 0, 4 => 0
      | 1, 0 => 3936  | 1, 1 => 14016  | 1, 2 => 30240  | 1, 3 => 19008 | 1, 4 => 0
      | 2, 0 => 14160 | 2, 1 => 46848  | 2, 2 => 75552  | 2, 3 => 41472 | 2, 4 => 1776
      | 3, 0 => 29536 | 3, 1 => 97408  | 3, 2 => 118560 | 3, 3 => 54336 | 3, 4 => 7104
      | 4, 0 => 31008 | 4, 1 => 102336 | 4, 2 => 110400 | 4, 3 => 49344 | 4, 4 => 11424
      | 5, 0 => 15168 | 5, 1 => 49536  | 5, 2 => 57600  | 5, 3 => 31872 | 5, 4 => 8640
      | 6, 0 => 2608  | 6, 1 => 10432  | 6, 2 => 15648  | 6, 3 => 10432 | 6, 4 => 2608
      | _, _ => 0
  refine le_of_bernstein_eq (c := c) hs0 hs1 hu0 hu1 (le_refl 0) ?_
  dsimp only [boundedTurningPoly, bernsteinGrid64, bernsteinRow4, c]
  norm_num; ring

/-- Sharp upper bound `boundedTurningPolyAlt s u ≤ 2816` for all `s, u ∈ [0, 1]`. -/
theorem boundedTurningPolyAlt_le {s u : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) : boundedTurningPolyAlt s u ≤ 2816 := by
  let c : Fin 7 → Fin 5 → ℕ := fun i j ↦ match i.1, j.1 with
      | 0, 0 => 2816  | 0, 1 => 8960   | 0, 2 => 9984   | 0, 3 => 3840  | 0, 4 => 0
      | 1, 0 => 16896 | 1, 1 => 52032  | 1, 2 => 54432  | 1, 3 => 19008 | 1, 4 => 0
      | 2, 0 => 41088 | 2, 1 => 125760 | 2, 2 => 125664 | 2, 3 => 41472 | 2, 4 => 1776
      | 3, 0 => 50848 | 3, 1 => 159616 | 3, 2 => 157728 | 3, 3 => 54336 | 3, 4 => 7104
      | 4, 0 => 33888 | 4, 1 => 110400 | 4, 2 => 115008 | 4, 3 => 49344 | 4, 4 => 11424
      | 5, 0 => 12864 | 5, 1 => 42624  | 5, 2 => 52992  | 5, 3 => 31872 | 5, 4 => 8640
      | 6, 0 => 2608  | 6, 1 => 10432  | 6, 2 => 15648  | 6, 3 => 10432 | 6, 4 => 2608
      | _, _ => 0
  refine le_of_bernstein_eq (c := c) hs0 hs1 hu0 hu1 (le_refl 0) ?_
  dsimp only [boundedTurningPolyAlt, bernsteinGrid64, bernsteinRow4, c]
  norm_num; ring

/-- The Case A bounding polynomial $h(s, u)$ for the Chichra class $\mathcal{R}_1$. -/
def chichraPoly (s u : ℝ) : ℝ :=
  76288 * s ^ 6 +
    64 * u * (1 - s ^ 2) *
      (1740 * s ^ 4 + 6 * s ^ 2 * (2986 - 1447 * s ^ 2) * u +
        4 * (1621 * s ^ 4 - 2189 * s ^ 2 + 1216) * u ^ 2 + 2511 * s ^ 2 * (1 - s ^ 2) * u ^ 3) +
    10368 * (1 - s ^ 2) * (1 - u ^ 2) *
      (31 * (1 - s ^ 2) * s * u ^ 2 + 2 * (3 + 13 * s ^ 2) * s * u + 57 * s ^ 3) +
    5184 * (1 - s ^ 2) * (1 - u ^ 2) * ((1 - s ^ 2) * (31 * u ^ 2 + 225) + 32 * s ^ 2 * u)

/-- Definitional formula for `Papers.arxiv_2506_16212.chichraPoly`. -/
theorem chichraPoly_def (s u : ℝ) :
    chichraPoly s u =
      76288 * s ^ 6 +
        64 * u * (1 - s ^ 2) *
          (1740 * s ^ 4 + 6 * s ^ 2 * (2986 - 1447 * s ^ 2) * u +
            4 * (1621 * s ^ 4 - 2189 * s ^ 2 + 1216) * u ^ 2 +
            2511 * s ^ 2 * (1 - s ^ 2) * u ^ 3) +
        10368 * (1 - s ^ 2) * (1 - u ^ 2) *
          (31 * (1 - s ^ 2) * s * u ^ 2 + 2 * (3 + 13 * s ^ 2) * s * u + 57 * s ^ 3) +
        5184 * (1 - s ^ 2) * (1 - u ^ 2) * ((1 - s ^ 2) * (31 * u ^ 2 + 225) + 32 * s ^ 2 * u) := by
  rw [chichraPoly]

/-- The Case B bounding polynomial $h_1(s, u)$ for the Chichra class $\mathcal{R}_1$. -/
def chichraPolyAlt (s u : ℝ) : ℝ :=
  76288 * s ^ 6 +
    64 * u * (1 - s ^ 2) *
      (1740 * s ^ 4 + 6 * s ^ 2 * (2986 - 1447 * s ^ 2) * u +
        4 * (1621 * s ^ 4 - 2189 * s ^ 2 + 1216) * u ^ 2 + 2511 * s ^ 2 * (1 - s ^ 2) * u ^ 3) +
    10368 * (1 - s ^ 2) * (1 - u ^ 2) *
      (31 * (1 - s ^ 2) * s * u ^ 2 + 2 * (3 + 13 * s ^ 2) * s * u + 57 * s ^ 3) +
    165888 * (1 - s ^ 2) * (1 - u ^ 2) * (8 * (1 - s ^ 2) * u + s ^ 2)

/-- Definitional formula for `Papers.arxiv_2506_16212.chichraPolyAlt`. -/
theorem chichraPolyAlt_def (s u : ℝ) :
    chichraPolyAlt s u =
      76288 * s ^ 6 +
        64 * u * (1 - s ^ 2) *
          (1740 * s ^ 4 + 6 * s ^ 2 * (2986 - 1447 * s ^ 2) * u +
            4 * (1621 * s ^ 4 - 2189 * s ^ 2 + 1216) * u ^ 2 +
            2511 * s ^ 2 * (1 - s ^ 2) * u ^ 3) +
        10368 * (1 - s ^ 2) * (1 - u ^ 2) *
          (31 * (1 - s ^ 2) * s * u ^ 2 + 2 * (3 + 13 * s ^ 2) * s * u + 57 * s ^ 3) +
        165888 * (1 - s ^ 2) * (1 - u ^ 2) * (8 * (1 - s ^ 2) * u + s ^ 2) := by
  rw [chichraPolyAlt]

/-- Sharp upper bound `chichraPoly s u ≤ 1166400` for all `s, u ∈ [0, 1]`. -/
theorem chichraPoly_le {s u : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    chichraPoly s u ≤ 1166400 := by
  let c : Fin 7 → Fin 5 → ℕ := fun i j ↦ match i.1, j.1 with
      | 0, 0 => 0        | 0, 1 => 0        | 0, 2 => 974592   | 0, 3 => 1637888  | 0, 4 => 824000
      | 1, 0 => 0        | 1, 1 => 0        | 1, 2 => 5526144  | 1, 3 => 9246720  | 1, 4 => 5006208
      | 2, 0 => 2301696  | 2, 1 => 9040896  | 2, 2 => 23166336 | 2, 3 => 25095936 | 2, 4 => 12204288
      | 3, 0 => 8615808  | 3, 1 => 33592320 | 3, 2 => 53961600 | 3, 3 => 40363264 | 3, 4 => 15235072
      | 4, 0 => 10870848 | 4, 1 => 41920512 | 4, 2 => 59402496 | 4, 3 => 38185728 | 4, 4 => 11118528
      | 5, 0 => 5692032  | 5, 1 => 21861120 | 5, 2 => 31244544 | 5, 3 => 20337408 | 5, 4 => 5261952
      | 6, 0 => 1059008  | 6, 1 => 4298240  | 6, 2 => 6509568  | 6, 3 => 4360448  | 6, 4 => 1090112
      | _, _ => 0
  refine le_of_bernstein_eq (c := c) hs0 hs1 hu0 hu1 (by positivity : 0 ≤ 31104 * (s - u) ^ 2) ?_
  dsimp only [chichraPoly, bernsteinGrid64, bernsteinRow4, c]
  norm_num; ring

/-- Sharp upper bound `chichraPolyAlt s u ≤ 1166400` for all `s, u ∈ [0, 1]`. -/
theorem chichraPolyAlt_le {s u : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    chichraPolyAlt s u ≤ 1166400 := by
  let c : Fin 7 → Fin 5 → ℕ := fun i j ↦ match i.1, j.1 with
      | 0, 0 => 1166400  | 0, 1 => 3338496  | 0, 2 => 3017088  | 0, 3 => 1700096  | 0, 4 => 855104
      | 1, 0 => 6998400  | 1, 1 => 19968768 | 1, 2 => 17594496 | 1, 3 => 9433344  | 1, 4 => 5130624
      | 2, 0 => 17330112 | 2, 1 => 51757056 | 2, 2 => 48702720 | 2, 3 => 25220352 | 2, 4 => 12390912
      | 3, 0 => 22073472 | 3, 1 => 71539200 | 3, 2 => 76273536 | 3, 3 => 40238848 | 3, 4 => 15359488
      | 4, 0 => 14893632 | 4, 1 => 52910592 | 4, 2 => 65509248 | 4, 3 => 37999104 | 4, 4 => 11149632
      | 5, 0 => 5484672  | 5, 1 => 21052416 | 5, 2 => 30580992 | 5, 3 => 20275200 | 5, 4 => 5261952
      | 6, 0 => 1090112  | 6, 1 => 4360448  | 6, 2 => 6540672  | 6, 3 => 4360448  | 6, 4 => 1090112
      | _, _ => 0
  refine le_of_bernstein_eq (c := c) hs0 hs1 hu0 hu1 (le_refl 0) ?_
  dsimp only [chichraPolyAlt, bernsteinGrid64, bernsteinRow4, c]
  norm_num; ring

end Papers.arxiv_2506_16212
