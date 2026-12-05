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
public import Papers.arxiv_2510_26617.TriangularRecurrences
public import Mathlib.Algebra.Order.Interval.Finset.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deshpande's Diophantine Quadruple and Introductory Triples (`arXiv:2510.26617`, Section 1)

This module formalizes Section 1 (together with the triangular square-completion identity from
Section 2) of Marija Bliznac Trebješanin, *On Diophantine triples containing a triangular number*
(`arXiv:2510.26617`).

We establish the summation formula $T_n = \sum_{i=1}^n i$ and triangular point-grid cardinality
interpretation for ordinary triangular numbers `Nat.polygonalNumber 3 n`, strict monotonicity and
positivity of $n \mapsto T_n$, the square completion $8 T_n + 1 = (2n + 1)^2$, non-triangularity
of $8$, Deshpande's parametric $D(1)$-quadruple $\{8, T_n, T_{n+4}, T_{4n^2 + 20n + 8}\}$ and its
induced $D(1)$-triple $\{T_n, T_{n+4}, T_{4n^2 + 20n + 8}\}$ of triangular numbers for $n > 0$, as
well as a formal counterexample and sharp $T_{n+4m}$ repair for the introductory $D(m^2)$-triple
family.

## Main declarations

- `Papers.arxiv_2510_26617.sum_Icc_one_eq_polygonalNumber_three`: triangular numbers as
  $\sum_{i \in [1, n]} i$.
- `Papers.arxiv_2510_26617.card_triangularGrid_eq_polygonalNumber_three`: cardinality of the
  triangular point grid $\{(i, j) : 1 \le i \le n,\, 1 \le j \le i\}$ equals $T_n$.
- `Papers.arxiv_2510_26617.strictMono_polygonalNumber_three`: strict monotonicity of
  `Nat.polygonalNumber 3`.
- `Papers.arxiv_2510_26617.polygonalNumber_three_pos_iff`:
  `0 < Nat.polygonalNumber 3 n ↔ 0 < n`.
- `Papers.arxiv_2510_26617.eight_mul_polygonalNumber_three_add_one`: $8 T_n + 1 = (2n + 1)^2$.
- `Papers.arxiv_2510_26617.not_exists_polygonalNumber_three_eq_eight`: $8$ is not a triangular
  number.
- `Papers.arxiv_2510_26617.isDiophantineTuple_deshpande_quadruple`:
  $\{8, T_n, T_{n+4}, T_{4n^2 + 20n + 8}\}$ is a $D(1)$-quadruple for every $n > 0$.
- `Papers.arxiv_2510_26617.isDiophantineTuple_deshpande_triple`:
  $\{T_n, T_{n+4}, T_{4n^2 + 20n + 8}\}$ is a $D(1)$-triple of triangular numbers for every
  $n > 0$.
- `Papers.arxiv_2510_26617.not_isDiophantineTuple_intro_verbatim_one_one`,
  `Papers.arxiv_2510_26617.not_forall_isDiophantineTuple_intro_verbatim`: formal refutations of
  the verbatim $\{T_n, T_{n+m}, T_{4(n^2 + (4m+1)n + 2m)}\}$ claim at $m = 1, n = 1$ and
  universally.
- `Papers.arxiv_2510_26617.isDiophantineTuple_intro_repaired`: repaired $D(m^2)$-triple
  $\{T_n, T_{n+4m}, T_{4(n^2 + (4m+1)n + 2m)}\}$ for all $m > 0$ and $n > 0$.

## Source correspondence

`arxiv_sub.tex` (Section 1, lines 36–58, and Section 2, line 130):
- Lines 38–41 ($D(n)$-$m$-tuples and Fermat's $\{1, 3, 8, 120\}$): modeled by
  `Finset.IsDiophantineSet`, `Finset.IsDiophantineTuple`, and `Finset.isDiophantineTuple_fermat` in
  `PaperLib.NumberTheory.DiophantineTuple.Basic`.
- Lines 44–46 (triangular grid of $n$ rows and $T_n = \sum_{i=1}^n i = n(n+1)/2$) and line 130
  ($8 T_n + 1 = (2n + 1)^2$):
  `Papers.arxiv_2510_26617.sum_Icc_one_eq_polygonalNumber_three`,
  `Papers.arxiv_2510_26617.card_triangularGrid_eq_polygonalNumber_three`,
  `Papers.arxiv_2510_26617.strictMono_polygonalNumber_three`,
  `Papers.arxiv_2510_26617.polygonalNumber_three_pos_iff`,
  `Papers.arxiv_2510_26617.eight_mul_polygonalNumber_three_add_one`,
  `Papers.arxiv_2510_26617.not_exists_polygonalNumber_three_eq_eight` (together with
  `Nat.polygonalNumber_three_left`). Note that line 130 of `arxiv_sub.tex` writes $(2N+1)^2$
  for $(2n+1)^2$.
- Lines 48–52 (Deshpande's $D(1)$-quadruple and $D(1)$-triple of triangular numbers):
  `Papers.arxiv_2510_26617.isDiophantineTuple_deshpande_quadruple`,
  `Papers.arxiv_2510_26617.isDiophantineTuple_deshpande_triple`.
- Lines 55–57 (introductory $D(m^2)$-triple family, counterexamples, and $T_{n+4m}$ repair):
  `Papers.arxiv_2510_26617.not_isDiophantineTuple_intro_verbatim_one_one`,
  `Papers.arxiv_2510_26617.not_forall_isDiophantineTuple_intro_verbatim`,
  `Papers.arxiv_2510_26617.isDiophantineTuple_intro_repaired`.

## Formalization notes

- **Section 1, lines 55–57 (`arxiv_sub.tex`)**: The text states
  verbatim that for each positive integer $m$ and any positive integer $n$,
  $\{T_n, T_{n+m}, T_{4(n^2 + (4m+1)n + 2m)}\}$ is a $D(m^2)$-triple. The second element $T_{n+m}$
  is a typographical slip for $T_{n+4m}$ (compare Section 2, lines 71–73). At $m = 1, n = 1$, the
  verbatim set is $\{T_1, T_2, T_{32}\} = \{1, 3, 528\}$, which fails property $D(1)$ because
  $3 \cdot 528 + 1 = 1585$ lies strictly between $39^2 = 1521$ and $40^2 = 1600$. We prove both the
  concrete counterexample
  `Papers.arxiv_2510_26617.not_isDiophantineTuple_intro_verbatim_one_one` and the universal
  negation `Papers.arxiv_2510_26617.not_forall_isDiophantineTuple_intro_verbatim`, alongside the
  sharp repaired theorem `Papers.arxiv_2510_26617.isDiophantineTuple_intro_repaired` for
  $\{T_n, T_{n+4m}, T_{4(n^2 + (4m+1)n + 2m)}\}$.
-/

public section

namespace Papers.arxiv_2510_26617

open PaperLib

/-! ### Triangular number identities -/

private lemma two_mul_polygonalNumber_three_int (n : ℕ) :
    2 * (Nat.polygonalNumber 3 n : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
  rw [Nat.coe_polygonalNumber (by decide) n]
  have h := Nat.two_mul_genPolygonal 3 n
  push_cast at h ⊢
  linarith

private lemma two_mul_polygonalNumber_three (n : ℕ) :
    2 * Nat.polygonalNumber 3 n = n * (n + 1) := by
  have hint : ((2 * Nat.polygonalNumber 3 n : ℕ) : ℤ) = ((n * (n + 1) : ℕ) : ℤ) := by
    push_cast
    exact two_mul_polygonalNumber_three_int n
  exact_mod_cast hint

/-- The $n$-th triangular number equals the sum of all positive integers at most $n$:
$\sum_{i \in [1, n]} i = T_n$. -/
theorem sum_Icc_one_eq_polygonalNumber_three (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, i = Nat.polygonalNumber 3 n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotMem : k + 1 ∉ Finset.Icc 1 k := by
      simp only [Finset.mem_Icc]
      omega
    rw [hstep, Finset.sum_insert hnotMem, ih]
    have h1 := two_mul_polygonalNumber_three k
    have h2 := two_mul_polygonalNumber_three (k + 1)
    nlinarith

/-- The number of points in a triangular grid of $n$ rows, where row $i$ ($1 \le i \le n$) has
$i$ points, equals the $n$-th triangular number $T_n$. -/
theorem card_triangularGrid_eq_polygonalNumber_three (n : ℕ) :
    ((Finset.Icc 1 n).sigma fun i ↦ Finset.Icc 1 i).card = Nat.polygonalNumber 3 n := by
  rw [Finset.card_sigma]
  simp only [Nat.card_Icc, add_tsub_cancel_right]
  exact sum_Icc_one_eq_polygonalNumber_three n

/-- The triangular number sequence $n \mapsto T_n$ is strictly increasing on $\mathbb{N}$. -/
theorem strictMono_polygonalNumber_three : StrictMono (Nat.polygonalNumber 3) := by
  intro a b hab
  have ha := two_mul_polygonalNumber_three a
  have hb := two_mul_polygonalNumber_three b
  nlinarith

/-- The $n$-th triangular number is positive if and only if $n$ is positive. -/
theorem polygonalNumber_three_pos_iff {n : ℕ} :
    0 < Nat.polygonalNumber 3 n ↔ 0 < n := by
  refine ⟨fun h ↦ ?_, fun h ↦ Nat.polygonalNumber_zero 3 ▸ strictMono_polygonalNumber_three h⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at h
  · exact hn

/-- Square completion identity $8 T_n + 1 = (2n + 1)^2$ for ordinary triangular numbers. -/
theorem eight_mul_polygonalNumber_three_add_one (n : ℕ) :
    8 * Nat.polygonalNumber 3 n + 1 = (2 * n + 1) ^ 2 := by
  have hint : ((8 * Nat.polygonalNumber 3 n + 1 : ℕ) : ℤ) = (((2 * n + 1) ^ 2 : ℕ) : ℤ) := by
    push_cast
    rw [Nat.coe_polygonalNumber (by decide) n]
    exact Nat.eight_mul_genPolygonal_three_add_one n
  exact_mod_cast hint

/-- The integer $8$ is not an ordinary triangular number. -/
theorem not_exists_polygonalNumber_three_eq_eight :
    ¬ ∃ n : ℕ, Nat.polygonalNumber 3 n = 8 := by
  rintro ⟨n, hn⟩
  have h2 := two_mul_polygonalNumber_three n
  rcases le_or_gt n 3 with hle | hgt <;> nlinarith

/-! ### Deshpande's Diophantine quadruple and triple -/

/-- Deshpande's parametric $D(1)$-quadruple: for every positive integer $n$,
$\{8, T_n, T_{n+4}, T_{4n^2 + 20n + 8}\}$ is a Diophantine quadruple with property $D(1)$. -/
theorem isDiophantineTuple_deshpande_quadruple {n : ℕ} (hn : 0 < n) :
    ({8, Nat.polygonalNumber 3 n, Nat.polygonalNumber 3 (n + 4),
      Nat.polygonalNumber 3 (4 * n ^ 2 + 20 * n + 8)} : Finset ℕ).IsDiophantineTuple 1 4 := by
  let b := Nat.polygonalNumber 3 n
  let c := Nat.polygonalNumber 3 (n + 4)
  let d := Nat.polygonalNumber 3 (4 * n ^ 2 + 20 * n + 8)
  let r := 2 * n + 1
  let s := 2 * n + 9
  let t := b + 2 * n + 1
  have hb2 : 2 * b = n * (n + 1) := two_mul_polygonalNumber_three n
  have hc2 : 2 * c = (n + 4) * (n + 5) := two_mul_polygonalNumber_three (n + 4)
  have hd2 : 2 * d = (4 * n ^ 2 + 20 * n + 8) * (4 * n ^ 2 + 20 * n + 9) :=
    two_mul_polygonalNumber_three (4 * n ^ 2 + 20 * n + 8)
  have hab : 8 ≠ b := fun h ↦ not_exists_polygonalNumber_three_eq_eight ⟨n, h.symm⟩
  have hac : 8 ≠ c := fun h ↦ not_exists_polygonalNumber_three_eq_eight ⟨n + 4, h.symm⟩
  have hbc : b ≠ c := (strictMono_polygonalNumber_three (by omega : n < n + 4)).ne
  have hr : 8 * b + 1 = r ^ 2 := eight_mul_polygonalNumber_three_add_one n
  have hs : 8 * c + 1 = s ^ 2 := by
    have hs0 := eight_mul_polygonalNumber_three_add_one (n + 4)
    have hsr : (2 * (n + 4) + 1) ^ 2 = s ^ 2 := by dsimp [s]; ring
    exact hs0.trans hsr
  have ht : b * c + 1 = t ^ 2 := by
    have h4 : 4 * (b * c + 1) = 4 * t ^ 2 := by
      calc 4 * (b * c + 1)
        _ = (2 * b) * (2 * c) + 4 := by ring
        _ = n * (n + 1) * ((n + 4) * (n + 5)) + 4 := by rw [hb2, hc2]
        _ = (n * (n + 1) + 4 * n + 2) ^ 2 := by ring
        _ = (2 * b + 4 * n + 2) ^ 2 := by rw [hb2]
        _ = 4 * t ^ 2 := by dsimp [t]; ring
    omega
  have hd_eq : 8 + b + c + 2 * 8 * b * c + 2 * r * s * t = d := by
    have h2 : 2 * (8 + b + c + 2 * 8 * b * c + 2 * r * s * t) = 2 * d := by
      calc 2 * (8 + b + c + 2 * 8 * b * c + 2 * r * s * t)
        _ = 16 + 2 * b + 2 * c + 8 * (2 * b) * (2 * c) +
              2 * r * s * (2 * b + 4 * n + 2) := by dsimp [t]; ring
        _ = 16 + n * (n + 1) + (n + 4) * (n + 5) +
              8 * (n * (n + 1)) * ((n + 4) * (n + 5)) +
              2 * (2 * n + 1) * (2 * n + 9) * (n * (n + 1) + 4 * n + 2) := by
          rw [hb2, hc2]
        _ = (4 * n ^ 2 + 20 * n + 8) * (4 * n ^ 2 + 20 * n + 9) := by ring
        _ = 2 * d := hd2.symm
    omega
  change ({8, b, c, d} : Finset ℕ).IsDiophantineTuple 1 4
  rw [← hd_eq]
  exact Finset.isDiophantineTuple_arkin_hoggatt_bergum
    (by decide) (polygonalNumber_three_pos_iff.mpr hn)
    (polygonalNumber_three_pos_iff.mpr (by omega)) hab hac hbc hr hs ht

/-- For every positive integer $n$, the three-element set
$\{T_n, T_{n+4}, T_{4n^2 + 20n + 8}\}$ is a $D(1)$-triple of triangular numbers. -/
theorem isDiophantineTuple_deshpande_triple {n : ℕ} (hn : 0 < n) :
    ({Nat.polygonalNumber 3 n, Nat.polygonalNumber 3 (n + 4),
      Nat.polygonalNumber 3 (4 * n ^ 2 + 20 * n + 8)} : Finset ℕ).IsDiophantineTuple 1 3 := by
  let S : Finset ℕ := {Nat.polygonalNumber 3 n, Nat.polygonalNumber 3 (n + 4),
    Nat.polygonalNumber 3 (4 * n ^ 2 + 20 * n + 8)}
  have hle : S.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
  exact ((Finset.isDiophantineTuple_insert_succ_iff hle).mp
    (isDiophantineTuple_deshpande_quadruple hn)).2.2.1

/-! ### Counterexample and repair for the parametric $D(m^2)$-triple family -/

private lemma isSquare_of_four_mul_eq_four_mul_sq {z r : ℤ} (h : 4 * z = 4 * (r * r)) :
    IsSquare z :=
  ⟨r, by linarith⟩

private lemma four_mul_polygonalNumber_three_mul_add_eq (x y : ℕ) (z : ℤ) :
    4 * ((Nat.polygonalNumber 3 x : ℤ) * (Nat.polygonalNumber 3 y : ℤ) + z) =
      (x : ℤ) * ((x : ℤ) + 1) * ((y : ℤ) * ((y : ℤ) + 1)) + 4 * z := by
  calc 4 * ((Nat.polygonalNumber 3 x : ℤ) * (Nat.polygonalNumber 3 y : ℤ) + z)
    _ = (2 * (Nat.polygonalNumber 3 x : ℤ)) * (2 * (Nat.polygonalNumber 3 y : ℤ)) + 4 * z := by
        ring
    _ = (x : ℤ) * ((x : ℤ) + 1) * ((y : ℤ) * ((y : ℤ) + 1)) + 4 * z := by
        rw [two_mul_polygonalNumber_three_int, two_mul_polygonalNumber_three_int]

/-- At $m = 1$ and $n = 1$, the set
$\{T_1, T_{1+1}, T_{4(1^2 + (4 \cdot 1 + 1) \cdot 1 + 2 \cdot 1)}\} = \{1, 3, 528\}$ is not a
$D(1^2)$-triple, since $3 \cdot 528 + 1 = 1585$ is not an integer square. -/
theorem not_isDiophantineTuple_intro_verbatim_one_one :
    ¬ ({Nat.polygonalNumber 3 1, Nat.polygonalNumber 3 (1 + 1),
      Nat.polygonalNumber 3 (4 * (1 ^ 2 + (4 * 1 + 1) * 1 + 2 * 1))} :
        Finset ℕ).IsDiophantineTuple ((1 : ℤ) ^ 2) 3 := by
  have h1 : Nat.polygonalNumber 3 1 = 1 := Nat.polygonalNumber_one 3
  have h2 : Nat.polygonalNumber 3 (1 + 1) = 3 := Nat.polygonalNumber_two (by decide)
  have h3 : Nat.polygonalNumber 3 (4 * (1 ^ 2 + (4 * 1 + 1) * 1 + 2 * 1)) = 528 := by
    rw [Nat.polygonalNumber_three_left]
    decide
  rw [h1, h2, h3, Finset.isDiophantineTuple_triple_iff]
  rintro ⟨_, _, _, _, _, _, _, _, r, hr⟩
  have hr1585 : r * r = 1585 := by push_cast at hr; linarith
  rcases le_or_gt r (-40) with hlo | hlo
  · nlinarith
  · rcases le_or_gt r 39 with hmid | hhi <;> nlinarith

/-- It is not true that for all positive integers $m$ and $n$, the three-element expression
$\{T_n, T_{n+m}, T_{4(n^2 + (4m+1)n + 2m)}\}$ forms a $D(m^2)$-triple. -/
theorem not_forall_isDiophantineTuple_intro_verbatim :
    ¬ ∀ m n : ℕ, 0 < m → 0 < n →
      ({Nat.polygonalNumber 3 n, Nat.polygonalNumber 3 (n + m),
        Nat.polygonalNumber 3 (4 * (n ^ 2 + (4 * m + 1) * n + 2 * m))} :
          Finset ℕ).IsDiophantineTuple ((m : ℤ) ^ 2) 3 :=
  fun h ↦ not_isDiophantineTuple_intro_verbatim_one_one (h 1 1 Nat.one_pos Nat.one_pos)

/-- For all positive integers $m$ and $n$, the set
$\{T_n, T_{n+4m}, T_{4(n^2 + (4m+1)n + 2m)}\}$ is a $D(m^2)$-triple of triangular numbers. -/
theorem isDiophantineTuple_intro_repaired {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ({Nat.polygonalNumber 3 n, Nat.polygonalNumber 3 (n + 4 * m),
      Nat.polygonalNumber 3 (4 * (n ^ 2 + (4 * m + 1) * n + 2 * m))} :
        Finset ℕ).IsDiophantineTuple ((m : ℤ) ^ 2) 3 := by
  let N := 4 * (n ^ 2 + (4 * m + 1) * n + 2 * m)
  have hlt1 : n < n + 4 * m := by omega
  have hlt2 : n + 4 * m < N := by dsimp [N]; nlinarith
  change ({Nat.polygonalNumber 3 n, Nat.polygonalNumber 3 (n + 4 * m),
    Nat.polygonalNumber 3 N} : Finset ℕ).IsDiophantineTuple ((m : ℤ) ^ 2) 3
  rw [Finset.isDiophantineTuple_triple_iff]
  refine ⟨polygonalNumber_three_pos_iff.mpr hn,
    polygonalNumber_three_pos_iff.mpr (by omega),
    polygonalNumber_three_pos_iff.mpr (by omega),
    (strictMono_polygonalNumber_three hlt1).ne,
    (strictMono_polygonalNumber_three (hlt1.trans hlt2)).ne,
    (strictMono_polygonalNumber_three hlt2).ne,
    ?_, ?_, ?_⟩
  · refine isSquare_of_four_mul_eq_four_mul_sq
      (r := (Nat.polygonalNumber 3 n : ℤ) + (m : ℤ) * (2 * (n : ℤ) + 1)) ?_
    rw [four_mul_polygonalNumber_three_mul_add_eq]
    have h4r :
        4 * (((Nat.polygonalNumber 3 n : ℤ) + (m : ℤ) * (2 * (n : ℤ) + 1)) *
          ((Nat.polygonalNumber 3 n : ℤ) + (m : ℤ) * (2 * (n : ℤ) + 1))) =
        (2 * (Nat.polygonalNumber 3 n : ℤ) + 2 * (m : ℤ) * (2 * (n : ℤ) + 1)) ^ 2 := by ring
    rw [h4r, two_mul_polygonalNumber_three_int]
    push_cast
    ring
  · let W : ℤ := (n : ℤ) ^ 2 + (4 * (m : ℤ) + 1) * (n : ℤ) + 2 * (m : ℤ)
    refine isSquare_of_four_mul_eq_four_mul_sq (r := W * (2 * (n : ℤ) + 1) - (m : ℤ)) ?_
    rw [four_mul_polygonalNumber_three_mul_add_eq]
    dsimp [N, W]
    ring
  · let W : ℤ := (n : ℤ) ^ 2 + (4 * (m : ℤ) + 1) * (n : ℤ) + 2 * (m : ℤ)
    refine isSquare_of_four_mul_eq_four_mul_sq
      (r := W * (2 * ((n : ℤ) + 4 * (m : ℤ)) + 1) + (m : ℤ)) ?_
    rw [four_mul_polygonalNumber_three_mul_add_eq]
    dsimp [N, W]
    ring

end Papers.arxiv_2510_26617
