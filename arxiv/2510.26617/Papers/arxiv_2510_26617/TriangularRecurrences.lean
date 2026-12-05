module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marija Bliznac Trebješanin, "On
   Diophantine triples containing a triangular number", arXiv:2510.26617 (v1),
   https://arxiv.org/abs/2510.26617v1, DOI: https://doi.org/10.1515/ms-2025-1077. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.DiophantineTuple.Basic
public import PaperLib.NumberTheory.Additive.PolygonalNumber.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Initial $D(m^2)$-Triples and Parameter Recurrences for Triangular Numbers

This module formalizes the triangular shift identity, the initial $D(m^2)$-pair and $D(m^2)$-triple
of triangular numbers, and the auxiliary recursive parameter sequences $s_k$, $N_k$, and $t_k$ from
Marija Bliznac Trebješanin, *On Diophantine triples containing a triangular number*
(`arXiv:2510.26617`).

For positive integers $m$ and $n$, starting from the $D(m^2)$-pair $\{T_n, T_{n + 4m}\}$ with
$T_n T_{n + 4m} + m^2 = r_1^2$ (`Papers.arxiv_2510_26617.triParamR1`), one extends it to the
$D(m^2)$-triple $\{T_n, T_{n + 4m}, T_{8 r_1}\}$ and defines integer and natural recurrences $s_k$
(`Papers.arxiv_2510_26617.triParamS`), $N_k$ (`Papers.arxiv_2510_26617.triIndexN`), and $t_k$
(`Papers.arxiv_2510_26617.triParamT`), establishing positivity and strict monotonicity of $s_k$
and $N_k$.

## Main declarations

- **Triangular shift identity**:
  `Papers.arxiv_2510_26617.polygonalNumber_three_eight_mul_add`.
- **Initial $D(m^2)$-pair and $D(m^2)$-triple**:
  `Papers.arxiv_2510_26617.triParamR1`,
  `Papers.arxiv_2510_26617.triParamR1_def`,
  `Papers.arxiv_2510_26617.two_mul_triParamR1`,
  `Papers.arxiv_2510_26617.le_triParamR1`,
  `Papers.arxiv_2510_26617.lt_triParamR1`,
  `Papers.arxiv_2510_26617.triParamR1_pos`,
  `Papers.arxiv_2510_26617.polygonalNumber_three_mul_add_four_mul_add_sq`,
  `Papers.arxiv_2510_26617.polygonalNumber_three_mul_eight_r1_add_sq`,
  `Papers.arxiv_2510_26617.polygonalNumber_three_add_four_mul_mul_eight_r1_add_sq`,
  `Papers.arxiv_2510_26617.isDiophantineTuple_pair_polygonalNumber_three`,
  `Papers.arxiv_2510_26617.isDiophantineTuple_triple_polygonalNumber_three_eight_r1`.
- **Recursive sequences $s_k$, $N_k$, and $t_k$**:
  `Papers.arxiv_2510_26617.triParamS`,
  `Papers.arxiv_2510_26617.triParamS_zero`,
  `Papers.arxiv_2510_26617.triParamS_one`,
  `Papers.arxiv_2510_26617.triParamS_succ_succ`,
  `Papers.arxiv_2510_26617.triParamS_add_one`,
  `Papers.arxiv_2510_26617.triParamS_nonneg`,
  `Papers.arxiv_2510_26617.coe_toNat_triParamS`,
  `Papers.arxiv_2510_26617.strictMono_triParamS`,
  `Papers.arxiv_2510_26617.triParamS_pos`,
  `Papers.arxiv_2510_26617.triIndexN`,
  `Papers.arxiv_2510_26617.triIndexN_zero`,
  `Papers.arxiv_2510_26617.triIndexN_one`,
  `Papers.arxiv_2510_26617.triIndexN_two`,
  `Papers.arxiv_2510_26617.triIndexN_succ_succ_succ`,
  `Papers.arxiv_2510_26617.triIndexN_three`,
  `Papers.arxiv_2510_26617.triIndexN_add_two`,
  `Papers.arxiv_2510_26617.coe_triIndexN_add_two`,
  `Papers.arxiv_2510_26617.strictMono_triIndexN`,
  `Papers.arxiv_2510_26617.triIndexN_pos`,
  `Papers.arxiv_2510_26617.triParamT`,
  `Papers.arxiv_2510_26617.triParamT_zero`,
  `Papers.arxiv_2510_26617.triParamT_succ`,
  `Papers.arxiv_2510_26617.triParamT_one`,
  `Papers.arxiv_2510_26617.triParamT_two`.

## Source correspondence

* `arxiv_sub.tex`:
  * Section 2 (`\label{sec_prvi}`, lines 69–155):
    * Initial $D(m^2)$-pair $\{T_n, T_{n + 4m}\}$ and triple $\{T_n, T_{n + 4m}, T_{8 r_1}\}$
      (lines 71–78):
      `Papers.arxiv_2510_26617.triParamR1`,
      `Papers.arxiv_2510_26617.two_mul_triParamR1`,
      `Papers.arxiv_2510_26617.le_triParamR1`,
      `Papers.arxiv_2510_26617.lt_triParamR1`,
      `Papers.arxiv_2510_26617.triParamR1_pos`,
      `Papers.arxiv_2510_26617.polygonalNumber_three_mul_add_four_mul_add_sq`,
      `Papers.arxiv_2510_26617.polygonalNumber_three_mul_eight_r1_add_sq`,
      `Papers.arxiv_2510_26617.polygonalNumber_three_add_four_mul_mul_eight_r1_add_sq`,
      `Papers.arxiv_2510_26617.isDiophantineTuple_pair_polygonalNumber_three`,
      `Papers.arxiv_2510_26617.isDiophantineTuple_triple_polygonalNumber_three_eight_r1`.
    * Recursive sequences $s_k$, $N_k$, and $t_k$ and recurrences \eqref{rek_s}–\eqref{rek_t}
      (`lines 80–96`):
      `Papers.arxiv_2510_26617.triParamS`,
      `Papers.arxiv_2510_26617.triParamS_succ_succ`,
      `Papers.arxiv_2510_26617.triParamS_add_one`,
      `Papers.arxiv_2510_26617.triParamS_nonneg`,
      `Papers.arxiv_2510_26617.strictMono_triParamS`,
      `Papers.arxiv_2510_26617.triParamS_pos`,
      `Papers.arxiv_2510_26617.triIndexN`,
      `Papers.arxiv_2510_26617.triIndexN_three`,
      `Papers.arxiv_2510_26617.triIndexN_add_two`,
      `Papers.arxiv_2510_26617.coe_triIndexN_add_two`,
      `Papers.arxiv_2510_26617.strictMono_triIndexN`,
      `Papers.arxiv_2510_26617.triIndexN_pos`,
      `Papers.arxiv_2510_26617.triParamT`,
      `Papers.arxiv_2510_26617.triParamT_succ`,
      `Papers.arxiv_2510_26617.triParamT_one`,
      `Papers.arxiv_2510_26617.triParamT_two`.
    * Triangular shift identity (`line 128`):
      `Papers.arxiv_2510_26617.polygonalNumber_three_eight_mul_add`.

## Formalization notes

None.
-/

public section

namespace Finset
export PaperLib.Finset (IsDiophantineTuple)
end Finset

namespace Papers.arxiv_2510_26617

open PaperLib

/-! ### Local triangular helpers and shift identity -/

private lemma two_mul_polygonalNumber_three_int (x : ℕ) :
    2 * (Nat.polygonalNumber 3 x : ℤ) = (x : ℤ) * ((x : ℤ) + 1) := by
  rw [Nat.coe_polygonalNumber (by decide : 2 ≤ 3)]
  have h := Nat.two_mul_genPolygonal 3 (x : ℤ)
  push_cast at h
  linarith

private lemma two_mul_polygonalNumber_three (x : ℕ) :
    2 * Nat.polygonalNumber 3 x = x * (x + 1) := by
  exact_mod_cast two_mul_polygonalNumber_three_int x

private lemma eight_mul_polygonalNumber_three_add_one_int (x : ℕ) :
    8 * (Nat.polygonalNumber 3 x : ℤ) + 1 = (2 * (x : ℤ) + 1) ^ 2 := by
  rw [Nat.coe_polygonalNumber (by decide : 2 ≤ 3), Nat.eight_mul_genPolygonal_three_add_one]

private lemma strictMono_polygonalNumber_three_aux : StrictMono (Nat.polygonalNumber 3) := by
  intro x y hxy
  have hx := two_mul_polygonalNumber_three x
  have hy := two_mul_polygonalNumber_three y
  have hmul : x * (x + 1) < y * (y + 1) := by nlinarith
  omega

private lemma polygonalNumber_three_pos_of_pos {x : ℕ} (hx : 0 < x) :
    0 < Nat.polygonalNumber 3 x := by
  simpa using strictMono_polygonalNumber_three_aux hx

/-- Shift identity $T_{8x + y} = 32x^2 + 4x(2y + 1) + T_y$ for ordinary triangular numbers. -/
theorem polygonalNumber_three_eight_mul_add (x y : ℕ) :
    Nat.polygonalNumber 3 (8 * x + y) =
      32 * x ^ 2 + 4 * x * (2 * y + 1) + Nat.polygonalNumber 3 y := by
  have h1 := two_mul_polygonalNumber_three (8 * x + y)
  have h2 := two_mul_polygonalNumber_three y
  linarith [show (8 * x + y) * (8 * x + y + 1) =
    2 * (32 * x ^ 2 + 4 * x * (2 * y + 1)) + y * (y + 1) by ring]

/-! ### Initial $D(m^2)$-pair and $D(m^2)$-triple -/

/-- Square-root parameter $r_1 = \frac{n^2 + (4m + 1)n + 2m}{2}$ satisfying
$T_n T_{n + 4m} + m^2 = r_1^2$. -/
def triParamR1 (m n : ℕ) : ℕ :=
  (n ^ 2 + (4 * m + 1) * n + 2 * m) / 2

/-- Defining formula for `Papers.arxiv_2510_26617.triParamR1`. -/
theorem triParamR1_def (m n : ℕ) :
    triParamR1 m n = (n ^ 2 + (4 * m + 1) * n + 2 * m) / 2 := by rfl

/-- Exact doubling identity $2 r_1 = n^2 + (4m + 1)n + 2m$ for all $m, n \in \mathbb{N}$. -/
theorem two_mul_triParamR1 (m n : ℕ) :
    2 * triParamR1 m n = n ^ 2 + (4 * m + 1) * n + 2 * m := by
  rw [triParamR1_def]
  have hn := two_mul_polygonalNumber_three n
  have h2 : n ^ 2 + (4 * m + 1) * n + 2 * m =
      (Nat.polygonalNumber 3 n + 2 * m * n + m) * 2 := by
    linarith [show n ^ 2 + (4 * m + 1) * n + 2 * m = n * (n + 1) + 4 * m * n + 2 * m by ring]
  rw [h2, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  linarith

/-- Lower bound $m \le r_1$ for all $m, n \in \mathbb{N}$. -/
theorem le_triParamR1 (m n : ℕ) : m ≤ triParamR1 m n := by
  have h := two_mul_triParamR1 m n
  have hnn : 0 ≤ n ^ 2 + (4 * m + 1) * n := by positivity
  omega

/-- Strict lower bound $m < r_1$ whenever $0 < n$. -/
theorem lt_triParamR1 {m n : ℕ} (hn : 0 < n) : m < triParamR1 m n := by
  have h := two_mul_triParamR1 m n
  have hpos : 0 < n ^ 2 + (4 * m + 1) * n := by positivity
  omega

/-- Strict positivity $0 < r_1$ whenever $0 < n$. -/
theorem triParamR1_pos {m n : ℕ} (hn : 0 < n) : 0 < triParamR1 m n :=
  (Nat.zero_le m).trans_lt (lt_triParamR1 hn)

/-- Fundamental identity $T_n T_{n + 4m} + m^2 = r_1^2$ for all $m, n \in \mathbb{N}$. -/
theorem polygonalNumber_three_mul_add_four_mul_add_sq (m n : ℕ) :
    Nat.polygonalNumber 3 n * Nat.polygonalNumber 3 (n + 4 * m) + m ^ 2 =
      triParamR1 m n ^ 2 := by
  have h1 := two_mul_polygonalNumber_three n
  have h2 := two_mul_polygonalNumber_three (n + 4 * m)
  have h3 := two_mul_triParamR1 m n
  have h4 : 4 * (Nat.polygonalNumber 3 n * Nat.polygonalNumber 3 (n + 4 * m) + m ^ 2) =
      4 * triParamR1 m n ^ 2 := by
    calc 4 * (Nat.polygonalNumber 3 n * Nat.polygonalNumber 3 (n + 4 * m) + m ^ 2)
      _ = (2 * Nat.polygonalNumber 3 n) * (2 * Nat.polygonalNumber 3 (n + 4 * m)) +
            4 * m ^ 2 := by ring
      _ = n * (n + 1) * ((n + 4 * m) * (n + 4 * m + 1)) + 4 * m ^ 2 := by rw [h1, h2]
      _ = (2 * triParamR1 m n) ^ 2 := by rw [h3]; ring
      _ = 4 * triParamR1 m n ^ 2 := by ring
  omega

private lemma polygonalNumber_three_eight_mul_int (x : ℕ) :
    (Nat.polygonalNumber 3 (8 * x) : ℤ) = 32 * (x : ℤ) ^ 2 + 4 * (x : ℤ) := by
  have h := polygonalNumber_three_eight_mul_add x 0
  simp only [add_zero, mul_zero, zero_add, mul_one, Nat.polygonalNumber_zero] at h
  exact_mod_cast h

/-- Square identity $T_n T_{8 r_1} + m^2 = (2 r_1 (2n + 1) - m)^2$ over $\mathbb{Z}$ for all
$m, n \in \mathbb{N}$. -/
theorem polygonalNumber_three_mul_eight_r1_add_sq (m n : ℕ) :
    (Nat.polygonalNumber 3 n : ℤ) * (Nat.polygonalNumber 3 (8 * triParamR1 m n) : ℤ) +
      (m : ℤ) ^ 2 = (2 * (triParamR1 m n : ℤ) * (2 * (n : ℤ) + 1) - (m : ℤ)) ^ 2 := by
  let r := (triParamR1 m n : ℤ)
  have h8 := eight_mul_polygonalNumber_three_add_one_int n
  have htn := two_mul_polygonalNumber_three_int n
  have hr1 : 2 * r = (n : ℤ) ^ 2 + (4 * (m : ℤ) + 1) * (n : ℤ) + 2 * (m : ℤ) := by
    dsimp [r]; exact_mod_cast two_mul_triParamR1 m n
  have hsub : r - (Nat.polygonalNumber 3 n : ℤ) = (m : ℤ) * (2 * (n : ℤ) + 1) := by linarith
  rw [polygonalNumber_three_eight_mul_int]
  calc (Nat.polygonalNumber 3 n : ℤ) * (32 * r ^ 2 + 4 * r) + (m : ℤ) ^ 2
    _ = 4 * r ^ 2 * (8 * (Nat.polygonalNumber 3 n : ℤ) + 1) -
          4 * r * (r - (Nat.polygonalNumber 3 n : ℤ)) + (m : ℤ) ^ 2 := by ring
    _ = (2 * r * (2 * (n : ℤ) + 1) - (m : ℤ)) ^ 2 := by rw [h8, hsub]; ring

/-- Square identity $T_{n + 4m} T_{8 r_1} + m^2 = (2 r_1 (2(n + 4m) + 1) + m)^2$ over
$\mathbb{Z}$ for all $m, n \in \mathbb{N}$. -/
theorem polygonalNumber_three_add_four_mul_mul_eight_r1_add_sq (m n : ℕ) :
    (Nat.polygonalNumber 3 (n + 4 * m) : ℤ) * (Nat.polygonalNumber 3 (8 * triParamR1 m n) : ℤ) +
      (m : ℤ) ^ 2 =
        (2 * (triParamR1 m n : ℤ) * (2 * ((n : ℤ) + 4 * (m : ℤ)) + 1) + (m : ℤ)) ^ 2 := by
  let r := (triParamR1 m n : ℤ)
  have h8 := eight_mul_polygonalNumber_three_add_one_int (n + 4 * m)
  have htn := two_mul_polygonalNumber_three_int (n + 4 * m)
  push_cast at h8 htn
  have hr1 : 2 * r = (n : ℤ) ^ 2 + (4 * (m : ℤ) + 1) * (n : ℤ) + 2 * (m : ℤ) := by
    dsimp [r]; exact_mod_cast two_mul_triParamR1 m n
  have hsub : (Nat.polygonalNumber 3 (n + 4 * m) : ℤ) - r =
      (m : ℤ) * (2 * ((n : ℤ) + 4 * (m : ℤ)) + 1) := by nlinarith
  rw [polygonalNumber_three_eight_mul_int]
  calc (Nat.polygonalNumber 3 (n + 4 * m) : ℤ) * (32 * r ^ 2 + 4 * r) + (m : ℤ) ^ 2
    _ = 4 * r ^ 2 * (8 * (Nat.polygonalNumber 3 (n + 4 * m) : ℤ) + 1) +
          4 * r * ((Nat.polygonalNumber 3 (n + 4 * m) : ℤ) - r) + (m : ℤ) ^ 2 := by ring
    _ = (2 * r * (2 * ((n : ℤ) + 4 * (m : ℤ)) + 1) + (m : ℤ)) ^ 2 := by rw [h8, hsub]; ring

/-- For positive integers $m$ and $n$, $\{T_n, T_{n + 4m}\}$ is a $D(m^2)$-pair. -/
theorem isDiophantineTuple_pair_polygonalNumber_three {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) :
    ({Nat.polygonalNumber 3 n,
      Nat.polygonalNumber 3 (n + 4 * m)} : Finset ℕ).IsDiophantineTuple ((m : ℤ) ^ 2) 2 := by
  rw [Finset.isDiophantineTuple_pair_iff]
  refine ⟨polygonalNumber_three_pos_of_pos hn, polygonalNumber_three_pos_of_pos (by omega),
    (strictMono_polygonalNumber_three_aux (by omega : n < n + 4 * m)).ne,
    ⟨(triParamR1 m n : ℤ), ?_⟩⟩
  have hsq : (Nat.polygonalNumber 3 n : ℤ) * (Nat.polygonalNumber 3 (n + 4 * m) : ℤ) +
      (m : ℤ) ^ 2 = (triParamR1 m n : ℤ) ^ 2 := by
    exact_mod_cast polygonalNumber_three_mul_add_four_mul_add_sq m n
  rw [hsq, sq]

/-- For positive integers $m$ and $n$, $\{T_n, T_{n + 4m}, T_{8 r_1}\}$ is a $D(m^2)$-triple. -/
theorem isDiophantineTuple_triple_polygonalNumber_three_eight_r1 {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) :
    ({Nat.polygonalNumber 3 n, Nat.polygonalNumber 3 (n + 4 * m),
      Nat.polygonalNumber 3 (8 * triParamR1 m n)} : Finset ℕ).IsDiophantineTuple
        ((m : ℤ) ^ 2) 3 := by
  have hr1_pos : 0 < triParamR1 m n := triParamR1_pos hn
  have hlt1 : n < n + 4 * m := by omega
  have hlt2 : n + 4 * m < 8 * triParamR1 m n := by
    have h2 := two_mul_triParamR1 m n
    nlinarith
  rw [Finset.isDiophantineTuple_triple_iff]
  refine ⟨polygonalNumber_three_pos_of_pos hn,
    polygonalNumber_three_pos_of_pos (by omega),
    polygonalNumber_three_pos_of_pos (by omega),
    (strictMono_polygonalNumber_three_aux hlt1).ne,
    (strictMono_polygonalNumber_three_aux (hlt1.trans hlt2)).ne,
    (strictMono_polygonalNumber_three_aux hlt2).ne,
    ⟨(triParamR1 m n : ℤ), ?_⟩,
    ⟨2 * (triParamR1 m n : ℤ) * (2 * (n : ℤ) + 1) - (m : ℤ), ?_⟩,
    ⟨2 * (triParamR1 m n : ℤ) * (2 * ((n : ℤ) + 4 * (m : ℤ)) + 1) + (m : ℤ), ?_⟩⟩
  · have hsq : (Nat.polygonalNumber 3 n : ℤ) * (Nat.polygonalNumber 3 (n + 4 * m) : ℤ) +
        (m : ℤ) ^ 2 = (triParamR1 m n : ℤ) ^ 2 := by
      exact_mod_cast polygonalNumber_three_mul_add_four_mul_add_sq m n
    rw [hsq, sq]
  · rw [polygonalNumber_three_mul_eight_r1_add_sq, sq]
  · rw [polygonalNumber_three_add_four_mul_mul_eight_r1_add_sq, sq]

/-! ### Recursive sequences $s_k$, $N_k$, and $t_k$ -/

/-- Recursive sequence $s_k$ satisfying $s_0 = r_1$, $s_1 = 2 r_1 (2n + 1) - m$, and
$s_{k+2} = 2 s_{k+1} (2n + 1) - s_k$. -/
def triParamS (m n : ℕ) : ℕ → ℤ
  | 0 => (triParamR1 m n : ℤ)
  | 1 => 2 * (triParamR1 m n : ℤ) * (2 * (n : ℤ) + 1) - (m : ℤ)
  | k + 2 => 2 * triParamS m n (k + 1) * (2 * (n : ℤ) + 1) - triParamS m n k

@[simp, grind =]
theorem triParamS_zero (m n : ℕ) : triParamS m n 0 = (triParamR1 m n : ℤ) := by rfl

@[simp, grind =]
theorem triParamS_one (m n : ℕ) :
    triParamS m n 1 = 2 * (triParamR1 m n : ℤ) * (2 * (n : ℤ) + 1) - (m : ℤ) := by rfl

/-- Second-order linear recurrence $s_{k+2} = 2 s_{k+1} (2n + 1) - s_k$. -/
@[simp, grind =]
theorem triParamS_succ_succ (m n k : ℕ) :
    triParamS m n (k + 2) =
      2 * triParamS m n (k + 1) * (2 * (n : ℤ) + 1) - triParamS m n k := by rfl

/-- Second-order linear recurrence $s_{k+1} = 2 s_k (2 N_0 + 1) - s_{k-1}$ for $k \ge 1$. -/
theorem triParamS_add_one {m n k : ℕ} (hk : 1 ≤ k) :
    triParamS m n (k + 1) =
      2 * triParamS m n k * (2 * (n : ℤ) + 1) - triParamS m n (k - 1) := by
  cases k with
  | zero => omega
  | succ j => exact triParamS_succ_succ m n j

private lemma nonneg_and_le_succ_triParamS (m n : ℕ) :
    ∀ k : ℕ, 0 ≤ triParamS m n k ∧ triParamS m n k ≤ triParamS m n (k + 1)
  | 0 => by
    rw [zero_add, triParamS_zero, triParamS_one]
    have hle : (m : ℤ) ≤ (triParamR1 m n : ℤ) := by exact_mod_cast le_triParamR1 m n
    have hn0 : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
    exact ⟨Nat.cast_nonneg _, by nlinarith⟩
  | k + 1 => by
    obtain ⟨h0, hle⟩ := nonneg_and_le_succ_triParamS m n k
    have h1 : 0 ≤ triParamS m n (k + 1) := h0.trans hle
    have hn0 : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
    refine ⟨h1, ?_⟩
    rw [triParamS_succ_succ]
    nlinarith

/-- Nonnegativity $0 \le s_k$ for all $m, n, k \in \mathbb{N}$. -/
theorem triParamS_nonneg (m n k : ℕ) : 0 ≤ triParamS m n k :=
  (nonneg_and_le_succ_triParamS m n k).1

/-- Casting `(triParamS m n k).toNat` back to `ℤ` recovers `triParamS m n k`. -/
theorem coe_toNat_triParamS (m n k : ℕ) :
    ((triParamS m n k).toNat : ℤ) = triParamS m n k :=
  Int.toNat_of_nonneg (triParamS_nonneg m n k)

/-- For positive integers $m$ and $n$, the sequence $s_k$ is strictly increasing. -/
theorem strictMono_triParamS {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    StrictMono (triParamS m n) := by
  refine strictMono_nat_of_lt_succ ?_
  intro k
  induction k with
  | zero =>
    rw [zero_add, triParamS_zero, triParamS_one]
    have hle : (m : ℤ) ≤ (triParamR1 m n : ℤ) := by exact_mod_cast le_triParamR1 m n
    have hmZ : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
    have hnZ : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn
    nlinarith
  | succ j ih =>
    have h0 : 0 ≤ triParamS m n j := triParamS_nonneg m n j
    have hnZ : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn
    rw [triParamS_succ_succ]
    nlinarith

/-- For positive integers $m$ and $n$, $0 < s_k$ for every $k \in \mathbb{N}$. -/
theorem triParamS_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (k : ℕ) :
    0 < triParamS m n k := by
  have h0 : 0 < triParamS m n 0 := by
    rw [triParamS_zero]
    exact Nat.cast_pos.mpr (lt_of_lt_of_le hm (le_triParamR1 m n))
  rcases k.eq_zero_or_pos with rfl | hk
  · exact h0
  · exact h0.trans (strictMono_triParamS hm hn hk)

/-- Recursive sequence $N_k$ of triangular indices defined by $N_0 = n$, $N_1 = n + 4m$,
$N_2 = 8 r_1$, and $N_{k+2} = 8 s_k + N_k$ for $k \ge 1$. -/
def triIndexN (m n : ℕ) : ℕ → ℕ
  | 0 => n
  | 1 => n + 4 * m
  | 2 => 8 * triParamR1 m n
  | k + 3 => 8 * (triParamS m n (k + 1)).toNat + triIndexN m n (k + 1)

@[simp, grind =]
theorem triIndexN_zero (m n : ℕ) : triIndexN m n 0 = n := by rfl

@[simp, grind =]
theorem triIndexN_one (m n : ℕ) : triIndexN m n 1 = n + 4 * m := by rfl

@[simp, grind =]
theorem triIndexN_two (m n : ℕ) : triIndexN m n 2 = 8 * triParamR1 m n := by rfl

@[simp, grind =]
theorem triIndexN_succ_succ_succ (m n k : ℕ) :
    triIndexN m n (k + 3) = 8 * (triParamS m n (k + 1)).toNat + triIndexN m n (k + 1) := by rfl

/-- Evaluation $N_3 = 8 s_1 + N_1$ at $k = 3$. -/
theorem triIndexN_three (m n : ℕ) :
    triIndexN m n 3 = 8 * (triParamS m n 1).toNat + triIndexN m n 1 := by rfl

/-- Index recurrence $N_{k+2} = 8 s_k + N_k$ on $\mathbb{N}$ for $k \ge 1$. -/
theorem triIndexN_add_two {m n k : ℕ} (hk : 1 ≤ k) :
    triIndexN m n (k + 2) = 8 * (triParamS m n k).toNat + triIndexN m n k := by
  cases k with
  | zero => omega
  | succ j => rfl

/-- Index recurrence $N_{k+2} = 8 s_k + N_k$ cast to $\mathbb{Z}$ for $k \ge 1$. -/
theorem coe_triIndexN_add_two {m n k : ℕ} (hk : 1 ≤ k) :
    (triIndexN m n (k + 2) : ℤ) = 8 * triParamS m n k + (triIndexN m n k : ℤ) := by
  rw [triIndexN_add_two hk]
  push_cast
  rw [coe_toNat_triParamS]

private lemma triIndexN_lt_succ_of_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∀ k : ℕ, triIndexN m n k < triIndexN m n (k + 1)
  | 0 => by simp; omega
  | 1 => by
    change triIndexN m n 1 < triIndexN m n 2
    rw [triIndexN_one, triIndexN_two]
    have h2 := two_mul_triParamR1 m n
    nlinarith
  | 2 => by
    have hs : triParamS m n 0 < triParamS m n 1 :=
      strictMono_triParamS hm hn (by decide : 0 < 1)
    have hZ : (triIndexN m n 2 : ℤ) < (triIndexN m n 3 : ℤ) := by
      rw [coe_triIndexN_add_two (by decide : 1 ≤ 1), triIndexN_two, triIndexN_one]
      push_cast
      rw [triParamS_zero] at hs
      linarith
    exact_mod_cast hZ
  | k + 3 => by
    have ih := triIndexN_lt_succ_of_pos hm hn (k + 1)
    have hs : triParamS m n (k + 1) < triParamS m n (k + 2) :=
      strictMono_triParamS hm hn (Nat.lt_succ_self (k + 1))
    have hZ : (triIndexN m n (k + 3) : ℤ) < (triIndexN m n (k + 4) : ℤ) := by
      have h3 := coe_triIndexN_add_two (m := m) (n := n) (k := k + 1) (by omega)
      have h4 := coe_triIndexN_add_two (m := m) (n := n) (k := k + 2) (by omega)
      have ihZ : (triIndexN m n (k + 1) : ℤ) < (triIndexN m n (k + 2) : ℤ) := by
        exact_mod_cast ih
      linarith
    exact_mod_cast hZ

/-- For positive integers $m$ and $n$, the index sequence $N_k$ is strictly increasing. -/
theorem strictMono_triIndexN {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    StrictMono (triIndexN m n) :=
  strictMono_nat_of_lt_succ (triIndexN_lt_succ_of_pos hm hn)

/-- For positive integers $m$ and $n$, $0 < N_k$ for every $k \in \mathbb{N}$. -/
theorem triIndexN_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (k : ℕ) :
    0 < triIndexN m n k := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simpa using hn
  · exact (by simpa using hn : 0 < triIndexN m n 0).trans (strictMono_triIndexN hm hn hk)

/-- Recursive sequence $t_k$ defined by $t_0 = m$ and
$t_{k+1} = 2 s_k (2 N_{k+1} + 1) + t_k$. -/
def triParamT (m n : ℕ) : ℕ → ℤ
  | 0 => (m : ℤ)
  | k + 1 => 2 * triParamS m n k * (2 * (triIndexN m n (k + 1) : ℤ) + 1) + triParamT m n k

@[simp, grind =]
theorem triParamT_zero (m n : ℕ) : triParamT m n 0 = (m : ℤ) := by rfl

/-- First-order recurrence $t_{k+1} = 2 s_k (2 N_{k+1} + 1) + t_k$. -/
@[simp, grind =]
theorem triParamT_succ (m n k : ℕ) :
    triParamT m n (k + 1) =
      2 * triParamS m n k * (2 * (triIndexN m n (k + 1) : ℤ) + 1) + triParamT m n k := by rfl

/-- Evaluation $t_1 = 2 r_1 (2(n + 4m) + 1) + m$. -/
theorem triParamT_one (m n : ℕ) :
    triParamT m n 1 =
      2 * (triParamR1 m n : ℤ) * (2 * ((n : ℤ) + 4 * (m : ℤ)) + 1) + (m : ℤ) := by
  rw [triParamT_succ, zero_add, triParamS_zero, triIndexN_one, triParamT_zero]
  push_cast
  ring

/-- Evaluation $t_2 = 2 s_1 (2 N_2 + 1) + t_1$. -/
theorem triParamT_two (m n : ℕ) :
    triParamT m n 2 =
      2 * triParamS m n 1 * (2 * (triIndexN m n 2 : ℤ) + 1) + triParamT m n 1 := by rfl

end Papers.arxiv_2510_26617
